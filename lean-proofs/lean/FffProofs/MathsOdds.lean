/- Targets 34, 35, 36, 56, 66: exact odds of the epoch regime, from uniform VRF bytes.

   What the live code does with the bytes (machine-checked in Epoch.lean on the live
   `tax_derivation.rs` / `carnage.rs`): the cheap side flips iff byte 0 < 192
   (`derive_taxes_spec`); the LOW/HIGH magnitudes are LOW_RATES[b % 4] / HIGH_RATES[b % 4] from
   bytes 1-4 (`lowOf`, `highOf`); Carnage triggers iff byte 5 < 11 (`carnage_trigger_spec`);
   with holdings it sells iff byte 6 < 5, else burns (`carnage_action_spec`); the target is CRIME
   iff byte 7 < 128 (`carnage_target_spec`).

   Model: each byte is uniform on 0..255 and the bytes are independent (ORAO VRF output; only the
   first 32 bytes are used). Probabilities are exact counts over all byte values, divided by
   256^n. The multi-epoch statements (35, 36, 56) assume every epoch consumes a fresh VRF output
   (a terminal VRF fallback keeps the previous rates and skips the flip; it is excluded). -/
import FffProofs.Epoch
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxRecDepth 100000

namespace FffProofs.Maths

/-- The probability of a byte event under a uniform byte. -/
def pByte (A : Finset (Fin 256)) : ℚ := (A.card : ℚ) / 256

def flipSet : Finset (Fin 256) := Finset.univ.filter (fun b => b.val < 192)
def stepSet (k : Nat) : Finset (Fin 256) := Finset.univ.filter (fun b => b.val % 4 = k)
def trigSet : Finset (Fin 256) := Finset.univ.filter (fun b => b.val < 11)
def sellSet : Finset (Fin 256) := Finset.univ.filter (fun b => b.val < 5)
def crimeSet : Finset (Fin 256) := Finset.univ.filter (fun b => b.val < 128)

/-- **Target 34.** Flip 3/4; each of the four rate steps exactly 1/4 (256 is a multiple of 4,
    so `b % 4` has no modulo bias); Carnage trigger 11/256; sell (given holdings) 5/256; target
    CRIME 1/2. -/
theorem odds_single :
    pByte flipSet = 3 / 4 ∧
    (∀ k < 4, pByte (stepSet k) = 1 / 4) ∧
    pByte trigSet = 11 / 256 ∧ pByte sellSet = 5 / 256 ∧ pByte crimeSet = 1 / 2 := by
  have h1 : flipSet.card = 192 := by decide
  have h3 : trigSet.card = 11 := by decide
  have h4 : sellSet.card = 5 := by decide
  have h5 : crimeSet.card = 128 := by decide
  have h2 : ∀ k < 4, (stepSet k).card = 64 := by decide
  refine ⟨?_, fun k hk => ?_, ?_, ?_, ?_⟩ <;> unfold pByte
  · rw [h1]; norm_num
  · rw [h2 k hk]; norm_num
  · rw [h3]; norm_num
  · rw [h4]; norm_num
  · rw [h5]; norm_num

/-- **Target 34, independence.** The events read different bytes, so for any events A₀..A₇ on
    bytes 0..7 the number of byte strings satisfying all of them is the product of the counts:
    the joint probability is the product of the single-byte probabilities. -/
theorem odds_independent (A : Fin 8 → Finset (Fin 256)) :
    ((Finset.univ.filter (fun v : Fin 8 → Fin 256 => ∀ i, v i ∈ A i)).card : ℚ) / 256 ^ 8
      = ∏ i, pByte (A i) := by
  have : Finset.univ.filter (fun v : Fin 8 → Fin 256 => ∀ i, v i ∈ A i) = Fintype.piFinset A := by
    ext v; simp [Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset]
  unfold pByte
  push_cast
  rw [Finset.prod_div_distrib]
  simp

/-- Example of the product rule: a Carnage that triggers, sells, and targets CRIME in the same
    epoch has probability 11/256 · 5/256 · 1/2 = 55/131072. -/
theorem odds_trigger_sell_crime :
    pByte trigSet * pByte sellSet * pByte crimeSet = 55 / 131072 := by
  obtain ⟨-, -, h3, h4, h5⟩ := odds_single
  rw [h3, h4, h5]; norm_num

/-! ## Target 35: the long run -/

/-- P(a given token is cheap after n epochs), starting from probability p₀: the chain flips with
    probability 3/4 each epoch, so p_{n+1} = 3/4·(1 − p_n) + 1/4·p_n. -/
def pCheap (p0 : ℚ) : Nat → ℚ
  | 0 => p0
  | n + 1 => 3 / 4 * (1 - pCheap p0 n) + 1 / 4 * pCheap p0 n

theorem pCheap_closed (p0 : ℚ) (n : Nat) : pCheap p0 n = 1 / 2 + (p0 - 1 / 2) * (-1 / 2) ^ n := by
  induction n with
  | zero => simp [pCheap]
  | succ n ih => rw [pCheap, ih, pow_succ]; ring

/-- Mean LOW and HIGH rates: each step is 1/4 (target 34), so E[LOW] = 250 bps and
    E[HIGH] = 1250 bps. -/
theorem mean_low_high :
    (∑ k : Fin 4, (1 / 4 : ℚ) * (100 * (k.val + 1))) = 250 ∧
    (∑ k : Fin 4, (1 / 4 : ℚ) * (1000 + 100 * (k.val + 1))) = 1250 := by
  constructor <;> simp [Fin.sum_univ_four] <;> norm_num

/-- Expected buy tax of a token after n epochs, in bps: cheap → LOW buy, expensive → HIGH buy. -/
def eBuy (p0 : ℚ) (n : Nat) : ℚ := pCheap p0 n * 250 + (1 - pCheap p0 n) * 1250
/-- Expected sell tax: cheap → HIGH sell, expensive → LOW sell. -/
def eSell (p0 : ℚ) (n : Nat) : ℚ := pCheap p0 n * 1250 + (1 - pCheap p0 n) * 250

/-- **Target 35.** From any start, each token is cheap with probability → 1/2 (exactly 1/2 from
    a fair start), and expected buy tax and expected sell tax both → 750 bps = 7.5%, with the gap
    halving each epoch: |E − 750| = 500 · |p₀ − 1/2| · (1/2)^n. -/
theorem long_run (p0 : ℚ) (n : Nat) :
    pCheap p0 n = 1 / 2 + (p0 - 1 / 2) * (-1 / 2) ^ n ∧
    eBuy p0 n = 750 - 1000 * (p0 - 1 / 2) * (-1 / 2) ^ n ∧
    eSell p0 n = 750 + 1000 * (p0 - 1 / 2) * (-1 / 2) ^ n ∧
    pCheap (1 / 2) n = 1 / 2 ∧ eBuy (1 / 2) n = 750 ∧ eSell (1 / 2) n = 750 := by
  have h := pCheap_closed p0 n
  have h' := pCheap_closed (1 / 2) n
  refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
  · unfold eBuy; rw [h]; ring
  · unfold eSell; rw [h]; ring
  · rw [h']; ring
  · unfold eBuy; rw [h']; ring
  · unfold eSell; rw [h']; ring

theorem long_run_limit (p0 : ℚ) (hp : 0 ≤ p0 ∧ p0 ≤ 1) (n : Nat) :
    |eBuy p0 n - 750| ≤ 500 / 2 ^ n ∧ |eSell p0 n - 750| ≤ 500 / 2 ^ n := by
  obtain ⟨-, hb, hs, -⟩ := long_run p0 n
  have hq : |p0 - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  have hpow : |(-1 / 2 : ℚ) ^ n| = 1 / 2 ^ n := by
    rw [abs_pow, show |(-1 / 2 : ℚ)| = 1 / 2 by norm_num, div_pow, one_pow]
  constructor
  · rw [hb, show (750 : ℚ) - 1000 * (p0 - 1 / 2) * (-1 / 2) ^ n - 750
        = -(1000 * ((p0 - 1 / 2) * (-1 / 2) ^ n)) by ring, abs_neg, abs_mul, abs_mul, hpow]
    have : |(1000 : ℚ)| = 1000 := by norm_num
    rw [this]
    calc 1000 * (|p0 - 1 / 2| * (1 / 2 ^ n)) ≤ 1000 * (1 / 2 * (1 / 2 ^ n)) := by gcongr
      _ = 500 / 2 ^ n := by ring
  · rw [hs, show (750 : ℚ) + 1000 * (p0 - 1 / 2) * (-1 / 2) ^ n - 750
        = 1000 * ((p0 - 1 / 2) * (-1 / 2) ^ n) by ring, abs_mul, abs_mul, hpow]
    have : |(1000 : ℚ)| = 1000 := by norm_num
    rw [this]
    calc 1000 * (|p0 - 1 / 2| * (1 / 2 ^ n)) ≤ 1000 * (1 / 2 * (1 / 2 ^ n)) := by gcongr
      _ = 500 / 2 ^ n := by ring

/-! ## Target 36: the flip straddle -/

/-- Buy a token while it is cheap (you pay its LOW buy rate, known when you buy), sell it `k`
    epochs later. The expected sell tax is 750 + 500·(−1/2)^k bps: 1250 if you sell in the same
    epoch (k = 0, the cheap token's HIGH sell), 500 one epoch later (k = 1: it flipped with
    probability 3/4 and then sells at LOW), 875 after two, → 750. -/
theorem straddle (k : Nat) : eSell 1 k = 750 + 500 * (-1 / 2) ^ k := by
  unfold eSell; rw [pCheap_closed]; ring

/-- With the LOW buy rate itself random (mean 250), the expected round-trip tax is
    1000 + 500·(−1/2)^k bps: 1500 (15%) within one epoch, 750 (7.5%) across one flip — the hand
    value in the target — then 1125, 937.5, … → 1000 (10%). LP fees and price moves excluded. -/
theorem straddle_total (k : Nat) : 250 + eSell 1 k = 1000 + 500 * (-1 / 2) ^ k := by
  rw [straddle]; ring

theorem straddle_values :
    250 + eSell 1 0 = 1500 ∧ 250 + eSell 1 1 = 750 ∧ 250 + eSell 1 2 = 1125 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [straddle_total] <;> norm_num

/-! ## Target 56: Carnage timing -/

/-- No trigger in k given epochs: exactly (245/256)^k (counting over the k trigger bytes). -/
theorem drought_exact (k : Nat) :
    ((Finset.univ.filter (fun v : Fin k → Fin 256 => ∀ i, 11 ≤ (v i).val)).card : ℚ) / 256 ^ k
      = (245 / 256) ^ k := by
  have : Finset.univ.filter (fun v : Fin k → Fin 256 => ∀ i, 11 ≤ (v i).val)
      = Fintype.piFinset (fun _ => Finset.univ.filter (fun b : Fin 256 => 11 ≤ b.val)) := by
    ext v; simp [Fintype.mem_piFinset]
  have hc : (Finset.univ.filter (fun b : Fin 256 => 11 ≤ b.val)).card = 245 := by decide
  rw [this, Fintype.card_piFinset]
  simp only [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast; rw [div_pow]

/-- Mean gap between Carnages: Σ_{n≥1} n · (11/256)·(245/256)^(n−1) = 256/11 ≈ 23.27 epochs. -/
theorem mean_gap :
    ∑' n : ℕ, ((n + 1 : ℝ) * (11 / 256) * (245 / 256) ^ n) = 256 / 11 := by
  have hq : ‖(245 / 256 : ℝ)‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num
  have h1 := tsum_coe_mul_geometric_of_norm_lt_one hq
  have h2 := tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 245 / 256) (by norm_num)
  have hs1 : Summable (fun n : ℕ => (n : ℝ) * (245 / 256) ^ n) :=
    (summable_pow_mul_geometric_of_norm_lt_one 1 hq).congr (fun n => by simp)
  have hs2 : Summable (fun n : ℕ => (245 / 256 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have : (fun n : ℕ => ((n + 1 : ℝ) * (11 / 256) * (245 / 256) ^ n))
      = fun n : ℕ => (11 / 256) * ((n : ℝ) * (245 / 256) ^ n) + (11 / 256) * (245 / 256 : ℝ) ^ n := by
    funext n; ring
  rw [this, Summable.tsum_add (hs1.mul_left _) (hs2.mul_left _), tsum_mul_left, tsum_mul_left, h1, h2]
  norm_num

/-- The k-epoch window starting at s, inside N epochs. -/
def window (N k : Nat) (s : Nat) : Finset (Fin N) :=
  Finset.univ.filter (fun i : Fin N => s ≤ i.val ∧ i.val < s + k)

theorem window_card (N k s : Nat) (h : s + k ≤ N) : (window N k s).card = k := by
  have : (window N k s).map Fin.valEmbedding = Finset.Ico s (s + k) := by
    ext x
    simp only [window, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨i, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, by omega⟩, ⟨h1, h2⟩, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, this, Nat.card_Ico]; omega

/-- Strings with no trigger anywhere in the window starting at s. -/
def droughtAt (N k s : Nat) : Finset (Fin N → Fin 256) :=
  Fintype.piFinset (fun i => if i ∈ window N k s then Finset.univ.filter (fun b : Fin 256 => 11 ≤ b.val)
    else Finset.univ)

theorem droughtAt_mem (N k s : Nat) (v : Fin N → Fin 256) :
    v ∈ droughtAt N k s ↔ ∀ i : Fin N, i ∈ window N k s → 11 ≤ (v i).val := by
  simp only [droughtAt, Fintype.mem_piFinset]
  constructor
  · intro h i hi; have := h i; rw [if_pos hi] at this; simpa using this
  · intro h i; split_ifs with hi
    · simpa using h i hi
    · exact Finset.mem_univ _

/-- One window: exactly (245/256)^k of all N-byte strings. -/
theorem droughtAt_prob (N k s : Nat) (h : s + k ≤ N) :
    ((droughtAt N k s).card : ℚ) / 256 ^ N = (245 / 256) ^ k := by
  have hc : (Finset.univ.filter (fun b : Fin 256 => 11 ≤ b.val)).card = 245 := by decide
  rw [droughtAt, Fintype.card_piFinset]
  have : ∀ i : Fin N, (if i ∈ window N k s then Finset.univ.filter (fun b : Fin 256 => 11 ≤ b.val)
      else Finset.univ).card = if i ∈ window N k s then 245 else 256 := by
    intro i; split_ifs <;> simp [hc]
  rw [Finset.prod_congr rfl (fun i _ => this i), Finset.prod_ite, Finset.prod_const,
    Finset.prod_const]
  have hw : (Finset.univ.filter (fun i : Fin N => i ∈ window N k s)) = window N k s := by
    ext i; simp
  have hn := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin N))) (fun i => i ∈ window N k s)
  rw [hw, window_card N k s h, Finset.card_univ, Fintype.card_fin] at hn
  rw [hw, window_card N k s h]
  have hN : N = k + (N - k) := by omega
  have e2 : (Finset.univ.filter (fun i : Fin N => ¬ i ∈ window N k s)).card = N - k := by omega
  rw [e2]
  push_cast
  rw [hN, pow_add]
  simp only [show k + (N - k) - k = N - k by omega]
  rw [div_pow]
  field_simp

/-- **Target 56, lifetime bound.** Over N epochs, the probability that SOME run of k
    consecutive epochs has no Carnage is at most (N − k + 1)·(245/256)^k (union bound over the
    window starts, counted exactly over all N-byte trigger strings). -/
theorem drought_union (N k : Nat) (hk : k ≤ N) :
    (((Finset.range (N - k + 1)).biUnion (droughtAt N k)).card : ℚ) / 256 ^ N
      ≤ (N - k + 1 : ℕ) * (245 / 256 : ℚ) ^ k := by
  have h1 := Finset.card_biUnion_le (s := Finset.range (N - k + 1)) (t := droughtAt N k)
  have h2 : (((Finset.range (N - k + 1)).biUnion (droughtAt N k)).card : ℚ)
      ≤ ∑ s ∈ Finset.range (N - k + 1), ((droughtAt N k s).card : ℚ) := by exact_mod_cast h1
  have h3 : ∀ s ∈ Finset.range (N - k + 1), ((droughtAt N k s).card : ℚ)
      = (245 / 256 : ℚ) ^ k * 256 ^ N := by
    intro s hs
    rw [Finset.mem_range] at hs
    have := droughtAt_prob N k s (by omega)
    rw [div_eq_iff (by positivity)] at this; exact this
  rw [Finset.sum_congr rfl h3, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ _ := h2
    _ = _ := by push_cast; ring

/-- Example: over one million epochs, a Carnage drought of 630 epochs or more has probability
    below one in a million. -/
theorem drought_example : ((1000000 - 630 + 1 : ℕ) : ℚ) * (245 / 256) ^ 630 < 1 / 1000000 := by
  have h : (999371 * 245 ^ 630 * 1000000 : ℕ) < 256 ^ 630 := by decide
  rw [div_pow, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]
  norm_num
  exact_mod_cast h

/-! ## Target 66: the grinding bound -/

/-- **Target 66.** A party who sees up to three VRF results for one epoch (the retry path allows
    at most three requests per generation; target 62, Epoch batch) and picks which one is
    consumed — adaptively, with full knowledge of all three — makes Carnage trigger with
    probability at most 1 − (245/256)³ = 2,071,091/16,777,216 ≈ 12.34%, against 11/256 ≈ 4.30%
    honestly. Counted exactly over the three results' trigger bytes, for ANY selection rule. -/
theorem grinding_bound (sel : (Fin 3 → Fin 256) → Fin 3) :
    ((Finset.univ.filter (fun v : Fin 3 → Fin 256 => (v (sel v)).val < 11)).card : ℚ) / 256 ^ 3
      ≤ 1 - (245 / 256) ^ 3 := by
  have hsub : Finset.univ.filter (fun v : Fin 3 → Fin 256 => (v (sel v)).val < 11)
      ⊆ (Finset.univ.filter (fun v : Fin 3 → Fin 256 => ∀ i, 11 ≤ (v i).val))ᶜ := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, not_forall,
      not_le] at hv ⊢
    exact ⟨sel v, hv⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_compl] at h1
  have hd := drought_exact 3
  have hc : (Finset.univ.filter (fun v : Fin 3 → Fin 256 => ∀ i, 11 ≤ (v i).val)).card
      = 245 ^ 3 := by
    rw [div_eq_iff (by norm_num)] at hd
    have : ((Finset.univ.filter (fun v : Fin 3 → Fin 256 => ∀ i, 11 ≤ (v i).val)).card : ℚ)
        = 245 ^ 3 := by rw [hd]; norm_num
    exact_mod_cast this
  rw [hc] at h1
  simp only [Fintype.card_fun, Fintype.card_fin] at h1
  have h1' : (Finset.univ.filter (fun v : Fin 3 → Fin 256 => (v (sel v)).val < 11)).card
      ≤ 2071091 := by simpa using h1
  have : ((Finset.univ.filter (fun v : Fin 3 → Fin 256 => (v (sel v)).val < 11)).card : ℚ)
      ≤ 2071091 := by exact_mod_cast h1'
  rw [div_le_iff₀ (by norm_num)]
  norm_num
  linarith

/-- The bound is attained: "consume the first result that triggers, if any". -/
theorem grinding_bound_tight :
    ((Finset.univ.filter (fun v : Fin 3 → Fin 256 => ∃ i, (v i).val < 11)).card : ℚ) / 256 ^ 3
      = 1 - (245 / 256) ^ 3 ∧ (1 - (245 / 256 : ℚ) ^ 3) = 2071091 / 16777216 := by
  constructor
  · have hd := drought_exact 3
    have hcompl : (Finset.univ.filter (fun v : Fin 3 → Fin 256 => ∃ i, (v i).val < 11))
        = (Finset.univ.filter (fun v : Fin 3 → Fin 256 => ∀ i, 11 ≤ (v i).val))ᶜ := by
      ext v; simp
    rw [hcompl, Finset.card_compl]
    simp only [Fintype.card_fun, Fintype.card_fin]
    have hle := Finset.card_le_univ (Finset.univ.filter (fun v : Fin 3 → Fin 256 => ∀ i, 11 ≤ (v i).val))
    have hc : (Finset.univ.filter (fun v : Fin 3 → Fin 256 => ∀ i, 11 ≤ (v i).val)).card
        = 14706125 := by
      rw [div_eq_iff (by norm_num)] at hd
      have : ((Finset.univ.filter (fun v : Fin 3 → Fin 256 => ∀ i, 11 ≤ (v i).val)).card : ℚ)
          = 14706125 := by rw [hd]; norm_num
      exact_mod_cast this
    rw [hc]; norm_num
  · norm_num

end FffProofs.Maths

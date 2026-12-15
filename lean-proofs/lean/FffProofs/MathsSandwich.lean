/- Targets 39, 40, 46, 54: the sandwich law, the NS-1 cap, and what one Carnage buy can do.

   NS-1 cap (live, by reading — `carnage_execution.rs:437-439`, `:490-506`, constants
   `constants.rs:385-391`, `:449`, `:459`; the Carnage batch is translating that file):
     f_bps = buy_tax_bps + sell_tax_bps + 2·AMM_FEE_BPS (AMM_FEE_BPS = 100),
     cap   = floor(reserve_sol · f_bps · 25 / (10000 · 54)),
   and a Carnage buy spends total_buy_amount ≤ cap (`carnage_execution.rs:291-297`).
   For a token, buy + sell ∈ [1200, 1800] (target 33, `Epoch.tax_sums`, live), so
   f_bps ∈ [1400, 2000]. -/
import FffProofs.Epoch
import FffProofs.AmmK
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Aeneas Aeneas.Std Result fff_pure

namespace FffProofs.Maths

/-! ## Target 39: the sandwich law -/

/-- Fee-free constant-product output: y·a/(x + a). -/
noncomputable def cp (x y a : ℝ) : ℝ := y * a / (x + a)

/-- Attacker buys `B` SOL of tokens, the victim buys `D`, the attacker sells all its tokens back,
    in a fee-free constant-product pool (R SOL, Y tokens). Returns the attacker's SOL profit. -/
noncomputable def sandwich (R Y B D : ℝ) : ℝ :=
  let t1 := cp R Y B
  let t2 := cp (R + B) (Y - t1) D
  cp (Y - t1 - t2) (R + B + D) t1 - B

/-- The profit in closed form: B·D·(2R + B + D) / ((R + B)² + B·D) (independent of Y). -/
theorem sandwich_eq (R Y B D : ℝ) (hR : 0 < R) (hY : 0 < Y) (hB : 0 ≤ B) (hD : 0 ≤ D) :
    sandwich R Y B D = B * D * (2 * R + B + D) / ((R + B) ^ 2 + B * D) := by
  unfold sandwich cp
  dsimp only
  have h1 : 0 < R + B := by linarith
  have h2 : 0 < R + B + D := by linarith
  have e1 : Y - Y * B / (R + B) = Y * R / (R + B) := by field_simp; ring
  rw [e1]
  have e2 : Y * R / (R + B) - Y * R / (R + B) * D / (R + B + D) = Y * R / (R + B + D) := by
    field_simp; ring
  rw [e2]
  have h3 : 0 < (R + B) ^ 2 + B * D := by positivity
  have h4 : Y * R / (R + B + D) + Y * B / (R + B) ≠ 0 := by positivity
  field_simp
  ring

/-- The profit per unit of front-run. -/
theorem sandwich_ratio_le (R B D : ℝ) (hR : 0 < R) (hB : 0 < B) (hD : 0 ≤ D) :
    B * D * (2 * R + B + D) / ((R + B) ^ 2 + B * D) ≤ B * (D * (2 * R + D) / R ^ 2) := by
  rw [div_le_iff₀ (by positivity)]
  rw [show B * (D * (2 * R + D) / R ^ 2) * ((R + B) ^ 2 + B * D)
      = B * D * ((2 * R + D) * ((R + B) ^ 2 + B * D) / R ^ 2) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hB.le hD, mul_nonneg (mul_nonneg hB.le hD) hD, sq_nonneg B,
    mul_nonneg hB.le hR.le, mul_nonneg (mul_nonneg hB.le hR.le) hD, mul_nonneg (mul_nonneg hB.le hB.le) hR.le]

/-- D(2R + D) ≤ f·R²  ⇔  D ≤ R(√(1+f) − 1). -/
theorem breakeven_iff (R D f : ℝ) (hR : 0 < R) (hD : 0 ≤ D) (hf : 0 ≤ f) :
    D * (2 * R + D) ≤ f * R ^ 2 ↔ D ≤ R * (Real.sqrt (1 + f) - 1) := by
  have key : D * (2 * R + D) ≤ f * R ^ 2 ↔ (R + D) ^ 2 ≤ (1 + f) * R ^ 2 := by
    constructor <;> intro h <;> nlinarith
  rw [key]
  have hs : Real.sqrt ((1 + f) * R ^ 2) = Real.sqrt (1 + f) * R := by
    rw [Real.sqrt_mul (by linarith), Real.sqrt_sq hR.le]
  constructor
  · intro h
    have := Real.sqrt_le_sqrt h
    rw [Real.sqrt_sq (by linarith), hs] at this
    nlinarith
  · intro h
    have h' : R + D ≤ Real.sqrt (1 + f) * R := by nlinarith
    have := pow_le_pow_left₀ (by linarith) h' 2
    rw [mul_pow, Real.sq_sqrt (by linarith)] at this
    linarith

/-- **Target 39, the sandwich law.** In a fee-free constant-product pool with R SOL, a victim
    buy of D SOL can be sandwiched with a profit above the round-trip friction f·B for SOME
    front-run B > 0 exactly when D > D* = R(√(1+f) − 1). At or below D*, every front-run size
    loses (profit ≤ f·B). (Friction is modelled, as in the code comment, as a cost f·B
    proportional to the front-run; the exact taxed lanes are in MathsLane.lean.) -/
theorem sandwich_law (R Y D f : ℝ) (hR : 0 < R) (hY : 0 < Y) (hD : 0 < D) (hf : 0 ≤ f) :
    (∀ B > 0, sandwich R Y B D ≤ f * B) ↔ D ≤ R * (Real.sqrt (1 + f) - 1) := by
  rw [← breakeven_iff R D f hR hD.le hf]
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    -- φ(B) = D(2R+B+D) − f((R+B)² + BD) is > 0 at B = 0; take B small
    set φ0 := D * (2 * R + D) - f * R ^ 2 with hφ0
    have hφ : 0 < φ0 := by linarith
    set c := |D - f * (2 * R + D)| + f + 1 with hc'
    have hcpos : 0 < c := by positivity
    set B := min 1 (φ0 / (2 * c)) with hBdef
    have hBpos : 0 < B := lt_min one_pos (by positivity)
    have hB1 : B ≤ 1 := min_le_left _ _
    have hB2 : B ≤ φ0 / (2 * c) := min_le_right _ _
    have hBc : B * c ≤ φ0 / 2 := by
      have := mul_le_mul_of_nonneg_right hB2 hcpos.le
      rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ (ne_of_gt hcpos)] at this
    have hpos : 0 < D * (2 * R + B + D) - f * ((R + B) ^ 2 + B * D) := by
      have expand : D * (2 * R + B + D) - f * ((R + B) ^ 2 + B * D)
          = φ0 + B * (D - f * (2 * R + D)) - f * B ^ 2 := by rw [hφ0]; ring
      rw [expand]
      have h1 : -(B * |D - f * (2 * R + D)|) ≤ B * (D - f * (2 * R + D)) := by
        rw [neg_le, ← mul_neg]; apply mul_le_mul_of_nonneg_left _ hBpos.le
        exact neg_le.mp (neg_abs_le _)
      have h2 : f * B ^ 2 ≤ f * B := by
        apply mul_le_mul_of_nonneg_left _ hf; nlinarith
      have h3 : B * c = B * |D - f * (2 * R + D)| + f * B + B := by rw [hc']; ring
      nlinarith
    have hgt := h B hBpos
    rw [sandwich_eq R Y B D hR hY hBpos.le hD.le] at hgt
    rw [div_le_iff₀ (by positivity)] at hgt
    nlinarith
  · intro h B hB
    rw [sandwich_eq R Y B D hR hY hB.le hD.le]
    calc _ ≤ B * (D * (2 * R + D) / R ^ 2) := sandwich_ratio_le R B D hR hB hD.le
      _ ≤ B * f := by
        apply mul_le_mul_of_nonneg_left _ hB.le
        rw [div_le_iff₀ (by positivity)]; linarith
      _ = f * B := by ring

/-! ## Target 40: the NS-1 cap is below break-even, for every reachable friction -/

/-- The compile-time inequality of `constants.rs:424-428`, at friction `f` bps. -/
def capIneq (f : Nat) : Prop := 20000 * 25 * 54 + f * 25 * 25 < 10000 * 54 * 54

/-- It is monotone: if it holds at f, it holds at every smaller f (so rustc's single check at
    f = 2000 covers [0, 2000]). It in fact holds exactly for f ≤ 3455 bps. -/
theorem capIneq_mono (f g : Nat) (hg : g ≤ f) (h : capIneq f) : capIneq g := by
  unfold capIneq at *; omega

theorem capIneq_iff (f : Nat) : capIneq f ↔ f ≤ 3455 := by unfold capIneq; omega

/-- **Target 40.** For f_bps > 0, the integer inequality is EQUIVALENT to "the cap ratio
    (25/54)·f is strictly below the break-even ratio √(1+f) − 1" (f = f_bps/10000). -/
theorem capIneq_iff_below_breakeven (fb : Nat) (hf : 0 < fb) :
    capIneq fb ↔ (25 / 54 : ℝ) * (fb / 10000) < Real.sqrt (1 + fb / 10000) - 1 := by
  set f : ℝ := fb / 10000 with hfdef
  have hfpos : 0 < f := by rw [hfdef]; positivity
  have hcap : 0 < (25 / 54 : ℝ) * f := by positivity
  -- c < √(1+f) − 1  ⇔  (1 + c)² < 1 + f  ⇔  2c + c² < f  ⇔  (×10⁴·54²/f) the integer form
  have step1 : (25 / 54 : ℝ) * f < Real.sqrt (1 + f) - 1 ↔ (1 + 25 / 54 * f) ^ 2 < 1 + f := by
    constructor
    · intro h
      have h' : 1 + 25 / 54 * f < Real.sqrt (1 + f) := by linarith
      have := pow_lt_pow_left₀ h' (by positivity) (two_ne_zero)
      rwa [Real.sq_sqrt (by linarith)] at this
    · intro h
      have := Real.sqrt_lt_sqrt (by positivity) h
      rw [Real.sqrt_sq (by positivity)] at this
      linarith
  rw [step1]
  have step2 : (1 + 25 / 54 * f) ^ 2 < 1 + f ↔
      (20000 * 25 * 54 + (fb : ℝ) * 25 * 25) < 10000 * 54 * 54 := by
    rw [hfdef]
    constructor <;> intro h
    · have hfb : (0 : ℝ) < fb := by exact_mod_cast hf
      nlinarith
    · have hfb : (0 : ℝ) < fb := by exact_mod_cast hf
      nlinarith
  rw [step2]
  unfold capIneq
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

/-- The live friction is always in [1400, 2000] bps (from the live `derive_taxes`), so the cap
    is strictly below break-even at every reachable epoch. -/
theorem cap_below_breakeven_live (v : Aeneas.Std.Array Aeneas.Std.U8 32#usize)
    (cur : fff_epoch.state.enums.Token) :
    fff_epoch.helpers.tax_derivation.derive_taxes v cur ⦃ cfg =>
      let fc := cfg.crime_buy_tax_bps.val + cfg.crime_sell_tax_bps.val + 200
      let ff := cfg.fraud_buy_tax_bps.val + cfg.fraud_sell_tax_bps.val + 200
      1400 ≤ fc ∧ fc ≤ 2000 ∧ 1400 ≤ ff ∧ ff ≤ 2000 ∧ capIneq fc ∧ capIneq ff ⦄ := by
  apply Aeneas.Std.WP.spec_mono (FffProofs.Epoch.tax_sums v cur)
  intro cfg h
  dsimp only at h ⊢
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, -, -⟩ := h
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩ <;> (rw [capIneq_iff]; omega)

/-! ## Target 46: what one Carnage buy can do -/

/-- The live cap formula (by reading). -/
def capN (R f : Nat) : Nat := R * f * 25 / (10000 * 54)

theorem capN_le (R f : Nat) (hf : f ≤ 2000) : capN R f * 54 ≤ R * 5 := by
  unfold capN
  have := Nat.div_mul_le_self (R * f * 25) (10000 * 54)
  have h2 : R * f * 25 ≤ R * 2000 * 25 := by
    apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_left _ hf
  have h3 : R * f * 25 / (10000 * 54) * 54 * 10000 ≤ R * f * 25 := by
    calc _ = R * f * 25 / (10000 * 54) * (10000 * 54) := by ring
      _ ≤ _ := Nat.div_mul_le_self _ _
  nlinarith

/-- **Target 46.** A Carnage buy of D ≤ cap (f ≤ 2000 bps) into a SOL pool (R SOL, Y tokens),
    through the live AMM helpers at any LP fee: it receives at most 5/59 ≈ 8.47% of the pool's
    tokens, and the spot price (SOL per token) rises by a factor of at most (59/54)² =
    3481/2916 ≈ 1.1938, i.e. at most +19.38%. Both bounds are attained in the limit of a full
    cap at f = 2000 with zero fee. -/
theorem carnage_buy_bounds (D R Y : U64) (fee : U16) (f : Nat) (hf : f ≤ 2000)
    (hR : 0 < R.val) (hY : 0 < Y.val) (hcap : D.val ≤ capN R.val f)
    (e : U128) (out : U64)
    (he : amm_math.calculate_effective_input D fee = ok (some e))
    (ho : amm_math.calculate_swap_output R Y e = ok (some out)) :
    (out.val : ℚ) / Y.val ≤ 5 / 59 ∧
    out.val < Y.val ∧
    ((R.val + D.val : ℕ) : ℚ) / (Y.val - out.val : ℕ) ≤ (3481 / 2916) * ((R.val : ℚ) / Y.val) := by
  have hea := effective_input_val D fee e he
  obtain ⟨hDen, hq⟩ := swap_output_val R Y e out ho
  have hD54 : D.val * 54 ≤ R.val * 5 :=
    le_trans (Nat.mul_le_mul_right 54 hcap) (capN_le R.val f hf)
  have hRq : (0 : ℚ) < R.val := by exact_mod_cast hR
  have hYq : (0 : ℚ) < Y.val := by exact_mod_cast hY
  -- out ≤ Y·e/(R+e) ≤ Y·D/(R+D)
  have hout : (out.val : ℚ) * (R.val + e.val) ≤ Y.val * e.val := by
    have := Nat.div_mul_le_self (Y.val * e.val) (R.val + e.val)
    rw [← hq] at this; exact_mod_cast this
  have hD : (D.val : ℚ) * 54 ≤ R.val * 5 := by exact_mod_cast hD54
  have hee : (e.val : ℚ) ≤ D.val := by exact_mod_cast hea
  have he0 : (0 : ℚ) ≤ e.val := Nat.cast_nonneg _
  have hout' : (out.val : ℚ) * (R.val + D.val) ≤ Y.val * D.val := by
    have hRe : (0 : ℚ) < R.val + e.val := by positivity
    have k0 : (0 : ℚ) ≤ Y.val * R.val * (D.val - e.val) :=
      mul_nonneg (mul_nonneg hYq.le hRq.le) (sub_nonneg.2 hee)
    have k1 : (Y.val : ℚ) * e.val * (R.val + D.val) ≤ Y.val * D.val * (R.val + e.val) := by
      nlinarith
    have k3 := mul_le_mul_of_nonneg_right hout (show (0 : ℚ) ≤ R.val + D.val by positivity)
    have k2 : (out.val : ℚ) * (R.val + D.val) * (R.val + e.val) ≤ Y.val * D.val * (R.val + e.val) := by
      nlinarith
    exact le_of_mul_le_mul_right k2 hRe
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ hYq (by norm_num)]
    nlinarith
  · have : (out.val : ℚ) < Y.val := by nlinarith
    exact_mod_cast this
  · have hlt : (out.val : ℚ) < Y.val := by nlinarith
    have hlt' : out.val < Y.val := by exact_mod_cast hlt
    push_cast [hlt'.le]
    have hpos : (0 : ℚ) < Y.val - out.val := by linarith
    rw [div_le_iff₀ hpos]
    -- Y − out ≥ Y·R/(R+D), and (R+D)² ≤ (59/54)²·R²
    have hYo : (Y.val : ℚ) * R.val ≤ (Y.val - out.val) * (R.val + D.val) := by nlinarith
    have hRD : ((R.val : ℚ) + D.val) * 54 ≤ R.val * 59 := by linarith
    have : ((R.val : ℚ) + D.val) * Y.val * R.val
        ≤ 3481 / 2916 * (R.val / Y.val) * (Y.val - out.val) * Y.val * R.val := by
      rw [show 3481 / 2916 * ((R.val : ℚ) / Y.val) * (Y.val - out.val) * Y.val * R.val
          = 3481 / 2916 * R.val * R.val * (Y.val - out.val) by field_simp]
      have hRD0 : (0 : ℚ) ≤ R.val + D.val := by positivity
      have hsq : ((R.val : ℚ) + D.val) ^ 2 ≤ 3481 / 2916 * (R.val : ℚ) ^ 2 := by nlinarith
      have m1 := mul_le_mul_of_nonneg_left hYo hRD0
      have m2 := mul_le_mul_of_nonneg_left hsq hpos.le
      nlinarith
    have hYR : (0 : ℚ) < Y.val * R.val := by positivity
    nlinarith

/-! ## Target 54: "burns ARE depth" -/

/-- **Target 54.** A Carnage buy of D > 0 SOL through the live AMM helpers, followed by burning
    what it bought (a burn takes tokens from Carnage's own vault, not from the pool): the pool's
    SOL reserve strictly rises (R → R + D), the price (SOL per token) strictly rises, and k never
    falls. The burn then removes the bought tokens from supply for good. -/
theorem burns_are_depth (D R Y : U64) (fee : U16) (e : U128) (out : U64)
    (hD : 0 < D.val) (hR : 0 < R.val) (hY : 0 < Y.val)
    (he : amm_math.calculate_effective_input D fee = ok (some e))
    (ho : amm_math.calculate_swap_output R Y e = ok (some out)) :
    R.val < R.val + D.val ∧
    out.val < Y.val ∧
    (R.val : ℚ) / Y.val < ((R.val + D.val : ℕ) : ℚ) / (Y.val - out.val : ℕ) ∧
    R.val * Y.val ≤ (R.val + D.val) * (Y.val - out.val) := by
  obtain ⟨hle, hk⟩ := swap_k_never_decreases D R Y fee e out he ho
  have hlt : out.val < Y.val := by
    obtain ⟨hDen, hq⟩ := swap_output_val R Y e out ho
    rw [hq]; apply Nat.div_lt_of_lt_mul; nlinarith
  refine ⟨by omega, hlt, ?_, hk⟩
  have hYq : (0 : ℚ) < Y.val := by exact_mod_cast hY
  have hpos : (0 : ℚ) < ((Y.val - out.val : ℕ) : ℚ) := by
    have : 0 < Y.val - out.val := by omega
    exact_mod_cast this
  rw [div_lt_div_iff₀ hYq hpos]
  push_cast [hlt.le]
  have hDq : (0 : ℚ) < D.val := by exact_mod_cast hD
  have ho0 : (0 : ℚ) ≤ out.val := Nat.cast_nonneg _
  nlinarith

end FffProofs.Maths

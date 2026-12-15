/- Targets 24 and 29: the Tax lanes' arithmetic, through every floor.

   Live flow at 09fa2c6fc (the Tax handlers are not machine-translated yet: an Aeneas limitation
   blocks `split.rs`, see docs/gap-report.md; so the lane glue below is BY READING, while every
   helper it calls is the live machine-translated one, linked by `*_live` theorems):
   - Buy (`swap_sol_buy.rs:136-146`): tax = calculate_tax(amount_in, buy_bps);
     sol_to_swap = amount_in − tax; the AMM (`swap_sol_pool`) takes sol_to_swap:
     effective = calculate_effective_input(sol_to_swap, lp_fee) = floor(x·(10000 − fee)/10000),
     out = calculate_swap_output(r_in, r_out, effective) = floor(r_out·e/(r_in + e)).
   - Sell (`swap_sol_sell.rs:201-222`, `:297-319`): the AMM is called with
     minimum_amount_out = gross_floor = ceil(min·10000/(10000 − bps)) (0 when min = 0 or
     bps ≥ 10000); gross = AMM output; tax = calculate_tax(gross, sell_bps); net = gross − tax;
     the user's check is net ≥ min. -/
import FffProofs.AmmMore
import FffProofs.Tax
open Aeneas Aeneas.Std Result fff_pure

namespace FffProofs.Maths

/-! ## Nat-level mirrors of the live helpers (each linked to the live code below) -/

/-- calculate_tax: floor(a × bps / 10000). -/
def taxN (a bps : Nat) : Nat := a * bps / 10000
/-- What is left after tax. -/
def netN (a bps : Nat) : Nat := a - taxN a bps
/-- calculate_effective_input: floor(a × (10000 − fee) / 10000). -/
def effN (a fee : Nat) : Nat := a * (10000 - fee) / 10000
/-- calculate_swap_output: floor(r_out × e / (r_in + e)). -/
def outN (rIn rOut e : Nat) : Nat := rOut * e / (rIn + e)
/-- The sell lane's gross floor (`swap_sol_sell.rs:205-221`). -/
def grossFloor (m bps : Nat) : Nat :=
  if 0 < m ∧ bps < 10000 then (m * 10000 + (10000 - bps) - 1) / (10000 - bps) else 0

theorem tax_live (a : U64) (bps : U16) (hb : bps.val ≤ 10000) :
    ∃ t : U64, tax_math.calculate_tax a bps = ok (some t) ∧ t.val = taxN a.val bps.val := by
  obtain ⟨t, h, hv⟩ := calculate_tax_spec a bps hb; exact ⟨t, h, hv⟩

theorem eff_live (a : U64) (fee : U16) (hf : fee.val ≤ 10000) :
    ∃ e : U128, amm_math.calculate_effective_input a fee = ok (some e) ∧
      e.val = effN a.val fee.val := by
  obtain ⟨e, h, hv⟩ := effective_input_spec a fee hf; exact ⟨e, h, hv⟩

theorem out_live (r_in r_out : U64) (e : U128) (he : e.val ≤ 18446744073709551615)
    (hd : r_in.val + e.val ≠ 0) :
    ∃ q : U64, amm_math.calculate_swap_output r_in r_out e = ok (some q) ∧
      q.val = outN r_in.val r_out.val e.val := by
  obtain ⟨q, h, hv⟩ := swap_output_spec r_in r_out e he hd; exact ⟨q, h, hv⟩

/-! ## Target 24: the sell floor is sound, and over-rejects by at most 2 raw units -/

/-- Soundness: any gross at or above the floor leaves the user at least `min` after tax. -/
theorem gross_floor_sound (m bps g : Nat) (hb : bps < 10000) (hg : grossFloor m bps ≤ g) :
    m ≤ netN g bps := by
  unfold netN taxN
  by_cases hm : 0 < m
  · unfold grossFloor at hg
    rw [if_pos (show 0 < m ∧ bps < 10000 from ⟨hm, hb⟩)] at hg
    set d := 10000 - bps with hd
    have hdpos : 0 < d := by omega
    -- g ≥ ceil(m·10000/d)  ⇒  g·d ≥ m·10000
    have h1 : m * 10000 ≤ g * d := by
      have h2 := (Nat.div_lt_iff_lt_mul hdpos).1 (Nat.lt_succ_of_le hg)
      have e : (g + 1) * d = g * d + d := by ring
      rw [Nat.succ_eq_add_one, e] at h2
      omega
    -- tax ≤ g·bps/10000 exactly, so g − tax ≥ g·d/10000 ≥ m
    have h5 : g * bps / 10000 * 10000 ≤ g * bps := Nat.div_mul_le_self _ _
    have h6 : g * 10000 = g * bps + g * d := by rw [hd, ← Nat.mul_add]; congr 1; omega
    have : g * bps / 10000 ≤ g := Nat.div_le_of_le_mul (by nlinarith)
    omega
  · omega

/-- Over-rejection is at most 2 raw units: if a gross `g` would in fact have met the user's
    minimum after tax, it is at most 2 below the floor (for any bps ≤ 5000; live sell rates are
    ≤ 1400). So the floor can only refuse sells within 2 raw units of the user's own limit. -/
theorem gross_floor_gap_le_two (m bps g : Nat) (hb : bps ≤ 5000) (hnet : m ≤ netN g bps) :
    grossFloor m bps ≤ g + 2 := by
  unfold grossFloor
  split_ifs with hc
  · obtain ⟨hm, -⟩ := hc
    unfold netN taxN at hnet
    set d := 10000 - bps with hd
    have hdpos : 0 < d := by omega
    -- m ≤ g − floor(g·bps/10000)  ⇒  (m − 1)·10000 < g·d
    have hq := Nat.lt_div_mul_add (a := g * bps) (b := 10000) (by norm_num)
    have h6 : g * 10000 = g * bps + g * d := by rw [hd, ← Nat.mul_add]; congr 1; omega
    have hlt : (m - 1) * 10000 < g * d := by
      have : g * bps / 10000 ≤ g := Nat.div_le_of_le_mul (by nlinarith)
      have hm1 : m + g * bps / 10000 ≤ g := by omega
      have := Nat.mul_le_mul_right 10000 hm1
      rw [Nat.add_mul] at this
      have e1 : (m - 1) * 10000 + 10000 = m * 10000 := by
        rw [← Nat.succ_mul]; congr 1; omega
      nlinarith
    -- floor value F satisfies F·d ≤ m·10000 + d − 1
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hdpos]
    have e1 : (m - 1) * 10000 + 10000 = m * 10000 := by rw [← Nat.succ_mul]; congr 1; omega
    have e2 : (g + 2).succ * d = g * d + 3 * d := by rw [Nat.succ_eq_add_one]; ring
    rw [e2]
    omega
  · omega

/-- The floor is NOT tight (refutes "exact"): at sell tax 1100 bps and minimum 9, a gross of 9
    would net 9 (the tax floors to 0), but the floor is 11, so the AMM refuses it. The gap of 2
    is attained, so `gross_floor_gap_le_two` cannot be improved. -/
theorem gross_floor_not_tight :
    netN 9 1100 = 9 ∧ grossFloor 9 1100 = 11 := by decide

/-- The same at a LOW rate, minimum 1: gross 1 nets 1 but the floor is 2 (bps 100). -/
theorem gross_floor_not_tight_low : netN 1 100 = 1 ∧ grossFloor 1 100 = 2 := by decide

/-! ## Target 29: paying more never gets you less, through every floor -/

theorem taxN_succ_le (a bps : Nat) (hb : bps ≤ 10000) : taxN (a + 1) bps ≤ taxN a bps + 1 := by
  unfold taxN
  rw [Nat.add_mul, one_mul]
  calc (a * bps + bps) / 10000 ≤ (a * bps + 10000) / 10000 := Nat.div_le_div_right (by omega)
    _ = a * bps / 10000 + 1 := by rw [Nat.add_div_right _ (by norm_num)]

/-- What is left after tax never falls when the amount grows (bps ≤ 10000). -/
theorem netN_mono (a b bps : Nat) (hb : bps ≤ 10000) (hab : a ≤ b) : netN a bps ≤ netN b bps := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    have h1 := taxN_succ_le n bps hb
    have h2 : taxN n bps ≤ n := by
      unfold taxN; exact Nat.div_le_of_le_mul (by nlinarith)
    unfold netN at *; omega

theorem effN_mono (a b fee : Nat) (hab : a ≤ b) : effN a fee ≤ effN b fee :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ hab)

theorem outN_mono (r R e1 e2 : Nat) (h : e1 ≤ e2) (hd : r + e1 ≠ 0) :
    outN r R e1 ≤ outN r R e2 := out_mono r R e1 e2 h hd

/-- The whole buy lane as the live helpers compute it: tax, then LP fee, then the curve. -/
def buyOut (bb fee rIn rOut a : Nat) : Nat := outN rIn rOut (effN (netN a bb) fee)
/-- The whole sell lane: LP fee, curve, then tax on the SOL out. -/
def sellNet (sb fee rIn rOut q : Nat) : Nat := netN (outN rIn rOut (effN q fee)) sb

/-- **Target 29 (buy).** More SOL in never buys fewer tokens (any pool with r_in > 0). -/
theorem buy_monotone (bb fee rIn rOut a b : Nat) (hb : bb ≤ 10000) (hr : 0 < rIn) (hab : a ≤ b) :
    buyOut bb fee rIn rOut a ≤ buyOut bb fee rIn rOut b :=
  outN_mono _ _ _ _ (effN_mono _ _ _ (netN_mono _ _ _ hb hab)) (by omega)

/-- **Target 29 (sell).** More tokens in never nets less SOL. -/
theorem sell_monotone (sb fee rIn rOut q p : Nat) (hs : sb ≤ 10000) (hr : 0 < rIn) (hqp : q ≤ p) :
    sellNet sb fee rIn rOut q ≤ sellNet sb fee rIn rOut p :=
  netN_mono _ _ _ hs (outN_mono _ _ _ _ (effN_mono _ _ _ hqp) (by omega))

/-- The sell lane's own check (net ≥ min, plus the AMM's gross ≥ floor) is monotone too: if a
    sell of `q` passes both, so does a sell of any `p ≥ q` from the same pool. -/
theorem sell_checks_monotone (sb fee rIn rOut m q p : Nat) (hs : sb ≤ 10000) (hr : 0 < rIn)
    (hqp : q ≤ p)
    (hq : grossFloor m sb ≤ outN rIn rOut (effN q fee) ∧ m ≤ sellNet sb fee rIn rOut q) :
    grossFloor m sb ≤ outN rIn rOut (effN p fee) ∧ m ≤ sellNet sb fee rIn rOut p :=
  ⟨le_trans hq.1 (outN_mono _ _ _ _ (effN_mono _ _ _ hqp) (by omega)),
   le_trans hq.2 (sell_monotone _ _ _ _ _ _ hs hr hqp)⟩

/-- Link: on live inputs, the live helpers compute exactly `buyOut` (when the lane succeeds). -/
theorem buy_lane_live (a : U64) (bb fee : U16) (hb : bb.val ≤ 10000) (hf : fee.val ≤ 10000)
    (tax : U64) (ht : tax_math.calculate_tax a bb = ok (some tax))
    (sw : U64) (hs : sw.val = a.val - tax.val)
    (e : U128) (he : amm_math.calculate_effective_input sw fee = ok (some e))
    (r_in r_out : U64) (o : U64) (ho : amm_math.calculate_swap_output r_in r_out e = ok (some o)) :
    o.val = buyOut bb.val fee.val r_in.val r_out.val a.val := by
  obtain ⟨t, h1, h1v⟩ := tax_live a bb hb
  rw [ht] at h1; have := Option.some.inj (Result.ok_injective h1); subst this
  obtain ⟨e', h2, h2v⟩ := eff_live sw fee hf
  rw [he] at h2; have := Option.some.inj (Result.ok_injective h2); subst this
  obtain ⟨hD, hq⟩ := swap_output_val r_in r_out e o ho
  unfold buyOut outN effN netN
  rw [hq, h2v, hs, h1v]; rfl

/-- Link: on live inputs, the live helpers compute exactly `sellNet`. -/
theorem sell_lane_live (q : U64) (sb fee : U16) (hsb : sb.val ≤ 10000) (hf : fee.val ≤ 10000)
    (e : U128) (he : amm_math.calculate_effective_input q fee = ok (some e))
    (r_in r_out : U64) (gross : U64)
    (ho : amm_math.calculate_swap_output r_in r_out e = ok (some gross))
    (tax : U64) (ht : tax_math.calculate_tax gross sb = ok (some tax))
    (net : U64) (hn : net.val = gross.val - tax.val) :
    net.val = sellNet sb.val fee.val r_in.val r_out.val q.val := by
  obtain ⟨e', h2, h2v⟩ := eff_live q fee hf
  rw [he] at h2; have := Option.some.inj (Result.ok_injective h2); subst this
  obtain ⟨hD, hq⟩ := swap_output_val r_in r_out e gross ho
  obtain ⟨t, h1, h1v⟩ := tax_live gross sb hsb
  rw [ht] at h1; have := Option.some.inj (Result.ok_injective h1); subst this
  unfold sellNet outN effN netN
  rw [hn, h1v, hq, h2v]; rfl

end FffProofs.Maths

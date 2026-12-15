/- Targets 87 and 88: the MOTION price band and the taxed dead band.

   The public cross-token cycle SOL → X → MOTION → Y → SOL (canon 01 items 22, 36a):
   - buy X with S SOL through its taxed lane: the pool sees (1 − b)S, prices a·(1 − b)S
     (a = 1 − f, f the LP fee), SOL reserve RX, token reserve TX;
   - the vault converts 100 X → 1 MOTION → 100 Y, i.e. X tokens to Y tokens 1:1 (the loss of the
     remainder below 100 raw units is NOT modelled; the vault must hold the inventory);
   - sell the Y tokens through Y's taxed lane: the pool prices a·q, SOL reserve RY, token
     reserve TY, and the seller keeps (1 − s) of the SOL out.
   Prices p_X = RX/TX, p_Y = RY/TY. Canon 01 item 36a:
     C_X = 100·p_X / ((1 − b)(1 − f))   (cost to make 1 MOTION from X, small size)
     R_Y = 100·p_Y·(1 − f)(1 − s)       (value of redeeming 1 MOTION into Y, small size).
   Everything over ℝ, no floors. -/
import FffProofs.MathsSandwich

namespace FffProofs.Maths

/-- SOL back from the cycle, for S SOL in. -/
noncomputable def cycleOut (RX TX RY TY a b s S : ℝ) : ℝ :=
  (1 - s) * cp TY RY (a * cp RX TX (a * ((1 - b) * S)))

/-- The cycle is ONE Möbius map: cycleOut S = α·S / (β + γ·S) with
    α = (1 − s)(1 − b)a²·RY·TX, β = RX·TY, γ = a(1 − b)(TY + a·TX). -/
theorem cycleOut_eq (RX TX RY TY a b s S : ℝ) (hRX : 0 < RX) (hTX : 0 < TX) (hTY : 0 < TY)
    (ha : 0 < a) (hb : b < 1) (hS : 0 ≤ S) :
    cycleOut RX TX RY TY a b s S =
      (1 - s) * (1 - b) * a ^ 2 * RY * TX * S / (RX * TY + a * (1 - b) * (TY + a * TX) * S) := by
  unfold cycleOut cp
  have hb' : 0 < 1 - b := by linarith
  have h1 : 0 < RX + a * ((1 - b) * S) := by positivity
  have h2 : 0 < RX * TY + a * (1 - b) * (TY + a * TX) * S := by positivity
  have h3 : TY + a * (TX * (a * ((1 - b) * S)) / (RX + a * ((1 - b) * S))) ≠ 0 := by positivity
  field_simp
  ring

/-- Profit of a Möbius cycle αS/(β + γS) − S is at most (√α − √β)²/γ, at every size S ≥ 0. -/
theorem mobius_profit_le (α β γ S : ℝ) (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ) (hS : 0 ≤ S) :
    α * S / (β + γ * S) - S ≤ (Real.sqrt α - Real.sqrt β) ^ 2 / γ := by
  set p := Real.sqrt α
  set q := Real.sqrt β
  have hp : p ^ 2 = α := Real.sq_sqrt hα
  have hq : q ^ 2 = β := Real.sq_sqrt hβ.le
  set t := β + γ * S with ht
  have htpos : 0 < t := by positivity
  rw [div_sub' (ne_of_gt htpos), div_le_div_iff₀ htpos hγ]
  have hS' : γ * S = t - β := by rw [ht]; ring
  have e : (α * S - t * S) * γ = (α - t) * (t - β) := by rw [← hS']; ring
  rw [e]
  nlinarith [sq_nonneg (t - p * q), hp, hq]

/-- The best size: when α ≥ β, S* = (√α·√β − β)/γ ≥ 0 earns exactly (√α − √β)²/γ. -/
theorem mobius_best (α β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ) (hαβ : β ≤ α) :
    let S := (Real.sqrt α * Real.sqrt β - β) / γ
    0 ≤ S ∧ α * S / (β + γ * S) - S = (Real.sqrt α - Real.sqrt β) ^ 2 / γ := by
  intro S
  have hα : 0 ≤ α := by linarith
  set p := Real.sqrt α with hpdef
  set q := Real.sqrt β with hqdef
  have hp : p ^ 2 = α := Real.sq_sqrt hα
  have hq : q ^ 2 = β := Real.sq_sqrt hβ.le
  have hq0 : 0 < q := Real.sqrt_pos.mpr hβ
  have hqp : q ≤ p := Real.sqrt_le_sqrt hαβ
  have hS0 : 0 ≤ S := by
    apply div_nonneg _ hγ.le
    nlinarith [mul_le_mul_of_nonneg_right hqp hq0.le]
  refine ⟨hS0, ?_⟩
  have ht : β + γ * S = p * q := by
    simp only [S]; field_simp; nlinarith [hq]
  rw [ht]
  have hpq : 0 < p * q := by nlinarith [mul_le_mul_of_nonneg_right hqp hq0.le]
  have hSe : S = (p * q - q ^ 2) / γ := by
    show (Real.sqrt α * Real.sqrt β - β) / γ = _
    rw [← hpdef, ← hqdef, hq]
  rw [hSe, ← hp]
  have hp0 : 0 < p := lt_of_lt_of_le hq0 hqp
  field_simp

/-- Below the band nothing is profitable, at any size. -/
theorem mobius_no_profit (α β γ S : ℝ) (hβ : 0 < β) (hγ : 0 < γ) (hS : 0 ≤ S) (h : α ≤ β) :
    α * S / (β + γ * S) ≤ S := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h hS, mul_nonneg hγ.le (mul_nonneg hS hS)]

/-- Profit at SOME size exists exactly when α > β. -/
theorem mobius_profit_iff (α β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ) :
    (∃ S, 0 < S ∧ S < α * S / (β + γ * S)) ↔ β < α := by
  constructor
  · rintro ⟨S, hS, hlt⟩
    by_contra h; push Not at h
    exact absurd (mobius_no_profit α β γ S hβ hγ hS.le h) (not_le.mpr hlt)
  · intro h
    obtain ⟨hS0, he⟩ := mobius_best α β γ hβ hγ h.le
    set S := (Real.sqrt α * Real.sqrt β - β) / γ with hSdef
    have hpq : Real.sqrt β < Real.sqrt α := Real.sqrt_lt_sqrt hβ.le h
    have hgain : 0 < (Real.sqrt α - Real.sqrt β) ^ 2 / γ := by
      apply div_pos _ hγ; nlinarith
    refine ⟨S, ?_, by linarith⟩
    rcases hS0.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso; rw [← heq] at he; simp at he; linarith

/-- The band edge in prices: α > β ⇔ R_Y > C_X, with C_X = 100·p_X/((1 − b)a) and
    R_Y = 100·p_Y·a(1 − s). -/
theorem band_edge (RX TX RY TY a b s : ℝ) (hRX : 0 < RX) (hTX : 0 < TX) (hRY : 0 < RY)
    (hTY : 0 < TY) (ha : 0 < a) (hb : b < 1) :
    RX * TY < (1 - s) * (1 - b) * a ^ 2 * RY * TX ↔
      100 * (RX / TX) / ((1 - b) * a) < 100 * (RY / TY) * a * (1 - s) := by
  have hb' : 0 < 1 - b := by linarith
  rw [div_lt_iff₀ (by positivity)]
  constructor <;> intro h
  · have e : 100 * (RY / TY) * a * (1 - s) * ((1 - b) * a) =
        100 * ((1 - s) * (1 - b) * a ^ 2 * RY * TX) / (TX * TY) := by field_simp
    have e2 : 100 * (RX / TX) = 100 * (RX * TY) / (TX * TY) := by field_simp
    rw [e, e2]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  · have e : 100 * (RY / TY) * a * (1 - s) * ((1 - b) * a) =
        100 * ((1 - s) * (1 - b) * a ^ 2 * RY * TX) / (TX * TY) := by field_simp
    have e2 : 100 * (RX / TX) = 100 * (RX * TY) / (TX * TY) := by field_simp
    rw [e, e2] at h
    have := (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < TX * TY)).mp h
    linarith

/-- **Target 87.** The public cycle SOL → X → MOTION → Y → SOL is profitable at SOME size iff
    R_Y > C_X (canon 01 item 36a's formulas). -/
theorem motion_band (RX TX RY TY a b s : ℝ) (hRX : 0 < RX) (hTX : 0 < TX) (hRY : 0 < RY)
    (hTY : 0 < TY) (ha : 0 < a) (hb : b < 1) :
    (∃ S, 0 < S ∧ S < cycleOut RX TX RY TY a b s S) ↔
      100 * (RX / TX) / ((1 - b) * a) < 100 * (RY / TY) * a * (1 - s) := by
  rw [← band_edge RX TX RY TY a b s hRX hTX hRY hTY ha hb]
  have hγ : 0 < a * (1 - b) * (TY + a * TX) := by
    have : 0 < 1 - b := by linarith
    positivity
  rw [← mobius_profit_iff _ _ _ (by positivity) hγ]
  constructor <;> rintro ⟨S, hS, h⟩ <;> refine ⟨S, hS, ?_⟩
  · rwa [cycleOut_eq RX TX RY TY a b s S hRX hTX hTY ha hb hS.le] at h
  · rwa [cycleOut_eq RX TX RY TY a b s S hRX hTX hTY ha hb hS.le]

/-- C and R are the small-size limits, and price impact only widens the band: at every size,
    making costs at least C_X per 100 tokens and redeeming returns at most R_Y per 100 tokens. -/
theorem make_cost_ge (RX TX a b S : ℝ) (hRX : 0 < RX) (hTX : 0 < TX) (ha : 0 < a) (hb : b < 1)
    (hS : 0 ≤ S) :
    cp RX TX (a * ((1 - b) * S)) * (100 * (RX / TX) / ((1 - b) * a)) ≤ 100 * S := by
  unfold cp
  have hb' : 0 < 1 - b := by linarith
  have h1 : 0 < RX + a * ((1 - b) * S) := by positivity
  rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
  have e : TX * (a * ((1 - b) * S)) * (100 * (RX / TX)) = 100 * RX * (a * (1 - b) * S) := by
    field_simp
  rw [e]
  have : 0 ≤ a * (1 - b) * S := by positivity
  nlinarith [mul_nonneg this this]

theorem redeem_value_le (RY TY a s q : ℝ) (hRY : 0 < RY) (hTY : 0 < TY) (ha : 0 < a)
    (hs : s ≤ 1) (hq : 0 ≤ q) :
    100 * ((1 - s) * cp TY RY (a * q)) ≤ q * (100 * (RY / TY) * a * (1 - s)) := by
  unfold cp
  have hs' : 0 ≤ 1 - s := by linarith
  have h1 : 0 < TY + a * q := by positivity
  have : RY * (a * q) / (TY + a * q) ≤ RY / TY * a * q := by
    rw [div_le_iff₀ h1]
    have e : RY / TY * a * q * (TY + a * q) = RY * (a * q) + RY / TY * (a * q) ^ 2 := by
      field_simp
    rw [e]; have : 0 ≤ RY / TY * (a * q) ^ 2 := by positivity
    linarith
  nlinarith [mul_le_mul_of_nonneg_left this hs']

/-- Without taxes and fees the band collapses: the cycle pays iff p_Y > p_X. -/
theorem band_frictionless (RX TX RY TY : ℝ) (hRX : 0 < RX) (hTX : 0 < TX) (hRY : 0 < RY)
    (hTY : 0 < TY) :
    (∃ S, 0 < S ∧ S < cycleOut RX TX RY TY 1 0 0 S) ↔ RX / TX < RY / TY := by
  rw [motion_band RX TX RY TY 1 0 0 hRX hTX hRY hTY one_pos (by norm_num)]
  constructor <;> intro h <;> [skip; skip] <;> simp only [sub_zero, mul_one] at * <;> linarith

/-- The best size and best profit of the cycle, in closed form. -/
theorem cycle_best_size (RX TX RY TY a b s : ℝ) (hRX : 0 < RX) (hTX : 0 < TX) (hTY : 0 < TY)
    (ha : 0 < a) (hb : b < 1) :
    let α := (1 - s) * (1 - b) * a ^ 2 * RY * TX
    let β := RX * TY
    let γ := a * (1 - b) * (TY + a * TX)
    (∀ S, 0 ≤ S → cycleOut RX TX RY TY a b s S - S ≤ (Real.sqrt α - Real.sqrt β) ^ 2 / γ) ∧
    (β ≤ α → let S := (Real.sqrt α * Real.sqrt β - β) / γ
      0 ≤ S ∧ cycleOut RX TX RY TY a b s S - S = (Real.sqrt α - Real.sqrt β) ^ 2 / γ) ∧
    (α ≤ β → ∀ S, 0 ≤ S → cycleOut RX TX RY TY a b s S ≤ S) := by
  intro α β γ
  have hb' : 0 < 1 - b := by linarith
  have hβ : 0 < β := by positivity
  have hγ : 0 < γ := by positivity
  refine ⟨fun S hS => ?_, fun h => ?_, fun h S hS => ?_⟩
  · by_cases hα : 0 ≤ α
    · rw [cycleOut_eq RX TX RY TY a b s S hRX hTX hTY ha hb hS]
      exact mobius_profit_le α β γ S hα hβ hγ hS
    · push Not at hα
      rw [cycleOut_eq RX TX RY TY a b s S hRX hTX hTY ha hb hS]
      have : α * S / (β + γ * S) ≤ S :=
        mobius_no_profit α β γ S hβ hγ hS (by linarith)
      have : 0 ≤ (Real.sqrt α - Real.sqrt β) ^ 2 / γ := by positivity
      show α * S / (β + γ * S) - S ≤ _
      linarith
  · obtain ⟨h0, he⟩ := mobius_best α β γ hβ hγ h
    refine ⟨h0, ?_⟩
    rw [cycleOut_eq RX TX RY TY a b s _ hRX hTX hTY ha hb h0]
    exact he
  · rw [cycleOut_eq RX TX RY TY a b s S hRX hTX hTY ha hb hS]
    exact mobius_no_profit α β γ S hβ hγ hS h

/-- **Target 88, the gap form.** The cycle pays at some size iff the price gap, measured on the
    HIGHER price, beats the round-trip loss L = 1 − (1 − b)(1 − s)a²:
    (p_Y − p_X)/p_Y > L. -/
theorem dead_band (RX TX RY TY a b s : ℝ) (hRX : 0 < RX) (hTX : 0 < TX) (hRY : 0 < RY)
    (hTY : 0 < TY) (ha : 0 < a) (hb : b < 1) :
    (∃ S, 0 < S ∧ S < cycleOut RX TX RY TY a b s S) ↔
      1 - (1 - b) * (1 - s) * a ^ 2 < (RY / TY - RX / TX) / (RY / TY) := by
  rw [motion_band RX TX RY TY a b s hRX hTX hRY hTY ha hb, ← band_edge RX TX RY TY a b s hRX hTX
    hRY hTY ha hb]
  have hpY : 0 < RY / TY := by positivity
  rw [sub_div, div_self (ne_of_gt hpY), sub_lt_sub_iff_left, div_lt_iff₀ hpY]
  have e : RX / TX = RX * TY / (TX * TY) := by field_simp
  have e2 : (1 - b) * (1 - s) * a ^ 2 * (RY / TY) =
      (1 - s) * (1 - b) * a ^ 2 * RY * TX / (TX * TY) := by field_simp
  rw [e, e2, div_lt_div_iff_of_pos_right (by positivity)]

/-- On the live cheap route (both LOW, LP fee 1%) the loss is at least 3.940399% (the 1%/1% pair),
    so inside a 3.940399% gap (measured on the higher price; 3940399/96059601 ≈ 4.102% measured on
    the lower price) no public cycle pays at any size. -/
theorem dead_band_live_cheap (bl sl : ℕ)
    (hb : bl = 100 ∨ bl = 200 ∨ bl = 300 ∨ bl = 400) (hs : sl = 100 ∨ sl = 200 ∨ sl = 300 ∨ sl = 400) :
    (3940399 / 100000000 : ℝ) ≤ 1 - (1 - (bl : ℝ) / 10000) * (1 - (sl : ℝ) / 10000) * (99 / 100) ^ 2 := by
  rcases hb with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl | rfl <;> norm_num

/-- The same threshold on the lower price: p_Y/p_X − 1 > 1/(1 − L) − 1 = 3940399/96059601. -/
theorem dead_band_lower_price :
    (1 : ℝ) / (1 - 3940399 / 100000000) - 1 = 3940399 / 96059601 := by norm_num

end FffProofs.Maths

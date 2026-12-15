/- Targets 42, 89: sandwiches in the exact taxed lane model.

   Lane model (canon 01 items 7, 8, 13; live LP fee 100 bps, so the fee factor is a = 99/100):
   - a taxed buy of B SOL sends x = (1 − b)·B into the pool (the tax is taken first), the pool's
     SOL reserve grows by x and the swap prices the effective input a·x;
   - a taxed sell of q tokens prices a·q and the seller keeps (1 − s) of the SOL out;
   - a Carnage buy pays no tax (swap_exempt), only the LP fee.
   Everything is over ℝ: floors are NOT modelled (see docs/batch-maths.md for the rounding
   argument).

   One formula covers every case. `lane3 X Y a m x V`: a constant-product pool with X on the
   input side and Y on the output side; the attacker puts x in (pool side), the victim puts V
   in (pool side), and the attacker puts m × (its first output) back the other way.
   - Buy sandwich (SOL side X): m = 1, the attacker keeps (1 − s) of what comes back and paid
     B = x/(1 − b). P&L ≤ 0 ⇔ (1 − b)(1 − s)·lane3 ≤ x.
   - Sell sandwich (token side X, attacker holds tokens): m = (1 − b)(1 − s) (sell tax on the SOL
     out, buy tax on the SOL back in). P&L ≤ 0 ⇔ lane3 ≤ x (tokens back ≤ tokens sold).
   Both are safe whenever K·(X + V)(X + a·V) ≤ X², K = (1 − b)(1 − s)·a² (`lane_key`). -/
import FffProofs.MathsSandwich

open Aeneas Aeneas.Std Result fff_pure

namespace FffProofs.Maths

/-- Three swaps through one pool: attacker in, victim in, attacker back out. -/
noncomputable def lane3 (X Y a m x V : ℝ) : ℝ :=
  let o1 := cp X Y (a * x)
  let o2 := cp (X + x) (Y - o1) (a * V)
  cp (Y - o1 - o2) (X + x + V) (a * (m * o1))

/-- The denominator of the closed form. -/
noncomputable def laneDen (X a m x V : ℝ) : ℝ :=
  X ^ 2 + (1 + a ^ 2 * m) * X * x + a ^ 2 * m * x ^ 2 + a ^ 3 * m * V * x

theorem laneDen_pos (X a m x V : ℝ) (hX : 0 < X) (ha : 0 ≤ a) (hm : 0 ≤ m) (hx : 0 ≤ x)
    (hV : 0 ≤ V) : 0 < laneDen X a m x V := by
  unfold laneDen; positivity

/-- Closed form: a²·m·x·(X + x + V)(X + x + aV) / (X² + (1 + a²m)Xx + a²m·x² + a³m·V·x). -/
theorem lane3_eq (X Y a m x V : ℝ) (hX : 0 < X) (hY : 0 < Y) (ha : 0 < a) (hm : 0 ≤ m)
    (hx : 0 ≤ x) (hV : 0 ≤ V) :
    lane3 X Y a m x V = a ^ 2 * m * x * (X + x + V) * (X + x + a * V) / laneDen X a m x V := by
  unfold lane3 cp
  dsimp only
  have h1 : 0 < X + a * x := by positivity
  have h2 : 0 < X + x + a * V := by positivity
  have e1 : Y - Y * (a * x) / (X + a * x) = Y * X / (X + a * x) := by field_simp; ring
  rw [e1]
  have e2 : Y * X / (X + a * x) - Y * X / (X + a * x) * (a * V) / (X + x + a * V) =
      Y * X * (X + x) / ((X + a * x) * (X + x + a * V)) := by field_simp; ring
  rw [e2]
  have hD := laneDen_pos X a m x V hX ha.le hm hx hV
  have h4 : Y * X * (X + x) / ((X + a * x) * (X + x + a * V)) +
      a * (m * (Y * (a * x) / (X + a * x))) ≠ 0 := by positivity
  unfold laneDen at hD ⊢
  field_simp
  ring

/-- The key inequality. If K ≤ a²μ and K(X + V)(X + aV) ≤ X², then for EVERY front-run x ≥ 0,
    K(X + x + V)(X + x + aV) ≤ X² + (1 + a²μ)Xx + a²μx² + a³μVx. -/
theorem lane_key (X x V a K μ : ℝ) (hX : 0 < X) (hx : 0 ≤ x) (hV : 0 ≤ V) (ha : 0 ≤ a)
    (hK : 0 ≤ K) (hKμ : K ≤ a ^ 2 * μ) (h : K * (X + V) * (X + a * V) ≤ X ^ 2) :
    K * (X + x + V) * (X + x + a * V) ≤ laneDen X a μ x V := by
  -- K(X + V) ≤ X, since X ≤ X + aV
  have hKV : K * (X + V) ≤ X := by
    have : K * (X + V) * X ≤ K * (X + V) * (X + a * V) :=
      mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg ha hV]) (by positivity)
    nlinarith
  have t1 : K * X * x ≤ a ^ 2 * μ * X * x := by
    have := mul_le_mul_of_nonneg_right hKμ (mul_nonneg hX.le hx); nlinarith
  have t2 : K * a * V * x ≤ a ^ 2 * μ * a * V * x := by
    have := mul_le_mul_of_nonneg_right hKμ (mul_nonneg (mul_nonneg ha hV) hx); nlinarith
  have t3 : K * x ^ 2 ≤ a ^ 2 * μ * x ^ 2 := mul_le_mul_of_nonneg_right hKμ (sq_nonneg x)
  have t4 : K * (X + V) * x ≤ X * x := mul_le_mul_of_nonneg_right hKV hx
  unfold laneDen
  nlinarith [t1, t2, t3, t4, h]

/-- **Buy sandwich, exact lane.** The attacker spends B SOL (taxed in at b), the victim puts V
    (pool side) in, the attacker sells everything back (taxed out at s). If
    (1 − b)(1 − s)a²(X + V)(X + aV) ≤ X², then for EVERY B ≥ 0 the attacker gets back ≤ B. -/
theorem buy_sandwich_safe (X Y a b s B V : ℝ) (hX : 0 < X) (hY : 0 < Y) (ha : 0 < a)
    (hb : b < 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hb0 : 0 ≤ b) (hB : 0 ≤ B) (hV : 0 ≤ V)
    (h : (1 - b) * (1 - s) * a ^ 2 * (X + V) * (X + a * V) ≤ X ^ 2) :
    (1 - s) * lane3 X Y a 1 ((1 - b) * B) V ≤ B := by
  have hx : 0 ≤ (1 - b) * B := mul_nonneg (by linarith) hB
  rw [lane3_eq X Y a 1 _ V hX hY ha zero_le_one hx hV]
  have hD := laneDen_pos X a 1 ((1 - b) * B) V hX ha.le zero_le_one hx hV
  have hK0 : 0 ≤ (1 - b) * (1 - s) * a ^ 2 := by
    have : 0 ≤ 1 - b := by linarith
    have : 0 ≤ 1 - s := by linarith
    positivity
  have hKa : (1 - b) * (1 - s) * a ^ 2 ≤ a ^ 2 * 1 := by
    have : (1 - b) * (1 - s) ≤ 1 := by nlinarith
    nlinarith [sq_nonneg a]
  have key := lane_key X ((1 - b) * B) V a _ 1 hX hx hV ha.le hK0 hKa h
  rw [mul_div_assoc', div_le_iff₀ hD]
  have := mul_le_mul_of_nonneg_left key hB
  nlinarith [this]

/-- **Sell sandwich, exact lane.** The attacker sells x tokens first (keeps (1 − s) of the SOL),
    the victim sells V tokens, the attacker buys back with all its SOL (taxed in at b). If
    (1 − b)(1 − s)a²(X + V)(X + aV) ≤ X² (X = token reserve), the attacker never ends with more
    tokens than it sold, for EVERY x ≥ 0. -/
theorem sell_sandwich_safe (X Y a b s x V : ℝ) (hX : 0 < X) (hY : 0 < Y) (ha : 0 < a)
    (hb : b ≤ 1) (hs1 : s ≤ 1) (hx : 0 ≤ x) (hV : 0 ≤ V)
    (h : (1 - b) * (1 - s) * a ^ 2 * (X + V) * (X + a * V) ≤ X ^ 2) :
    lane3 X Y a ((1 - b) * (1 - s)) x V ≤ x := by
  have hm : 0 ≤ (1 - b) * (1 - s) := mul_nonneg (by linarith) (by linarith)
  rw [lane3_eq X Y a _ x V hX hY ha hm hx hV]
  have hD := laneDen_pos X a _ x V hX ha.le hm hx hV
  have hK0 : 0 ≤ (1 - b) * (1 - s) * a ^ 2 := by positivity
  have hKa : (1 - b) * (1 - s) * a ^ 2 ≤ a ^ 2 * ((1 - b) * (1 - s)) := le_of_eq (by ring)
  have key := lane_key X x V a _ _ hX hx hV ha.le hK0 hKa h
  rw [div_le_iff₀ hD]
  have := mul_le_mul_of_nonneg_left key hx
  nlinarith [this]

/-- The condition is monotone in V: if it holds at V = cX it holds for every V ≤ cX. -/
theorem cond_of_ratio (X V a K c : ℝ) (hX : 0 < X) (hV : 0 ≤ V) (hVc : V ≤ c * X) (ha : 0 ≤ a)
    (hK : 0 ≤ K) (h : K * (1 + c) * (1 + a * c) ≤ 1) :
    K * (X + V) * (X + a * V) ≤ X ^ 2 := by
  have h1 : X + V ≤ X * (1 + c) := by nlinarith
  have h2 : X + a * V ≤ X * (1 + a * c) := by nlinarith [mul_le_mul_of_nonneg_left hVc ha]
  have h3 : (X + V) * (X + a * V) ≤ X * (1 + c) * (X * (1 + a * c)) :=
    mul_le_mul h1 h2 (by positivity) (by nlinarith)
  calc K * (X + V) * (X + a * V) = K * ((X + V) * (X + a * V)) := by ring
    _ ≤ K * (X * (1 + c) * (X * (1 + a * c))) := mul_le_mul_of_nonneg_left h3 hK
    _ = X ^ 2 * (K * (1 + c) * (1 + a * c)) := by ring
    _ ≤ X ^ 2 * 1 := mul_le_mul_of_nonneg_left h (sq_nonneg X)
    _ = X ^ 2 := by ring

/-! ## Live parameters -/

/-- The live fee factor (LP fee 100 bps). -/
noncomputable def aL : ℝ := 99 / 100
/-- K for a (buy, sell) bps pair. -/
noncomputable def KL (b s : ℕ) : ℝ := (1 - (b : ℝ) / 10000) * (1 - (s : ℝ) / 10000) * aL ^ 2
/-- The NS-1 cap ratio: cap = reserve_sol × f_bps × 25 / (10000 × 54), f_bps = b + s + 200. -/
noncomputable def cL (b s : ℕ) : ℝ := ((b : ℝ) + s + 200) * 25 / (10000 * 54)

def LowN (x : ℕ) : Prop := x = 100 ∨ x = 200 ∨ x = 300 ∨ x = 400
def HighN (x : ℕ) : Prop := x = 1100 ∨ x = 1200 ∨ x = 1300 ∨ x = 1400
/-- A live (buy, sell) pair for one token: one LOW and one HIGH, either way round (target 31). -/
def LivePair (b s : ℕ) : Prop := (LowN b ∧ HighN s) ∨ (HighN b ∧ LowN s)

theorem livePair_cases (b s : ℕ) (h : LivePair b s) :
    (b = 100 ∨ b = 200 ∨ b = 300 ∨ b = 400 ∨ b = 1100 ∨ b = 1200 ∨ b = 1300 ∨ b = 1400) ∧
    (s = 100 ∨ s = 200 ∨ s = 300 ∨ s = 400 ∨ s = 1100 ∨ s = 1200 ∨ s = 1300 ∨ s = 1400) ∧
    (b ≤ 400 ↔ 1100 ≤ s) := by
  unfold LivePair LowN HighN at h; omega

/-- **The cap clears the exact break-even at every live pair** (32 cases): K(1 + c)(1 + ac) ≤ 1
    (worst 0.97854 at 1%/11%), and a³c ≥ 1 − a² (needed for the inflated read, target 42). -/
theorem live_cap_conditions (b s : ℕ) (h : LivePair b s) :
    KL b s * (1 + cL b s) * (1 + aL * cL b s) ≤ 1 ∧ 1 - aL ^ 2 ≤ aL ^ 3 * cL b s ∧
    0 < cL b s := by
  unfold LivePair LowN HighN at h
  rcases h with ⟨hb, hs⟩ | ⟨hb, hs⟩ <;>
  rcases hb with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl | rfl <;>
  (unfold KL cL aL; norm_num)

theorem KL_nonneg (b s : ℕ) (h : LivePair b s) : 0 ≤ KL b s := by
  unfold LivePair LowN HighN at h
  rcases h with ⟨hb, hs⟩ | ⟨hb, hs⟩ <;>
  rcases hb with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl | rfl <;>
  (unfold KL aL; norm_num)

theorem livePair_bounds (b s : ℕ) (h : LivePair b s) :
    0 ≤ (b : ℝ) / 10000 ∧ (b : ℝ) / 10000 < 1 ∧ 0 ≤ (s : ℝ) / 10000 ∧ (s : ℝ) / 10000 ≤ 1 := by
  have := livePair_cases b s h
  have hb : b ≤ 1400 := by omega
  have hs : s ≤ 1400 := by omega
  have hb' : (b : ℝ) ≤ 1400 := by exact_mod_cast hb
  have hs' : (s : ℝ) ≤ 1400 := by exact_mod_cast hs
  refine ⟨by positivity, by linarith, by positivity, by linarith⟩

/-! ## Target 42: the cap read from reserves the attacker has just inflated -/

/-- Affine interpolation: if α ≥ 0 and α + β·m ≥ 0 with m > 0, then α + β·D ≥ 0 on [0, m]. -/
theorem affine_interp (α β m D : ℝ) (hm : 0 < m) (hD0 : 0 ≤ D) (hDm : D ≤ m) (h0 : 0 ≤ α)
    (h1 : 0 ≤ α + β * m) : 0 ≤ α + β * D := by
  have : 0 ≤ m * (α + β * D) := by
    have e : m * (α + β * D) = (m - D) * α + D * (α + β * m) := by ring
    rw [e]; exact add_nonneg (mul_nonneg (by linarith) h0) (mul_nonneg hD0 h1)
  by_contra hc
  have hlt : α + β * D < 0 := lt_of_not_ge hc
  nlinarith [mul_neg_of_pos_of_neg hm hlt]

/-- The inflated-read key inequality: the cap sees S = X + x, so D ≤ c·S. If K ≤ a²,
    K(1 + c)(1 + ac) ≤ 1 and a³c ≥ 1 − a², the attacker still loses for every x ≥ 0. -/
theorem inflated_key (X x D a K c : ℝ) (hX : 0 < X) (hx : 0 ≤ x) (hD : 0 ≤ D)
    (hDc : D ≤ c * (X + x)) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hK0 : 0 ≤ K) (hKa : K ≤ a ^ 2)
    (hc : 0 < c) (h1 : K * (1 + c) * (1 + a * c) ≤ 1) (h2 : 1 - a ^ 2 ≤ a ^ 3 * c) :
    K * (X + x + D) * (X + x + a * D) ≤ laneDen X a 1 x D := by
  set S := X + x with hS
  have hSpos : 0 < S := by rw [hS]; linarith
  -- aD² ≤ a·c·S·D
  have hsq : a * D ^ 2 ≤ a * c * S * D := by
    have : D * D ≤ c * S * D := mul_le_mul_of_nonneg_right hDc hD
    nlinarith [mul_le_mul_of_nonneg_left this ha0]
  have lhs_le : K * (S + D) * (S + a * D) ≤ K * S ^ 2 + K * S * (1 + a + a * c) * D := by
    have : K * (a * D ^ 2) ≤ K * (a * c * S * D) := mul_le_mul_of_nonneg_left hsq hK0
    nlinarith [this]
  have rhs_eq : laneDen X a 1 x D = S ^ 2 - (1 - a ^ 2) * x * S + a ^ 3 * D * x := by
    unfold laneDen; rw [hS]; ring
  -- endpoint D = 0
  have e0 : 0 ≤ (S ^ 2 - (1 - a ^ 2) * x * S) - K * S ^ 2 := by
    have : K * S ≤ X + a ^ 2 * x := by
      have : K * S ≤ a ^ 2 * S := mul_le_mul_of_nonneg_right hKa hSpos.le
      have : a ^ 2 * X ≤ X := by nlinarith [mul_le_mul ha1 ha1 ha0 (by linarith : (0:ℝ) ≤ 1)]
      rw [hS] at *; nlinarith
    have : (S ^ 2 - (1 - a ^ 2) * x * S) - K * S ^ 2 = S * ((X + a ^ 2 * x) - K * S) := by
      rw [hS]; ring
    rw [this]; exact mul_nonneg hSpos.le (by linarith)
  -- endpoint D = cS
  have e1 : 0 ≤ ((S ^ 2 - (1 - a ^ 2) * x * S) - K * S ^ 2) +
      (a ^ 3 * x - K * S * (1 + a + a * c)) * (c * S) := by
    have : ((S ^ 2 - (1 - a ^ 2) * x * S) - K * S ^ 2) +
        (a ^ 3 * x - K * S * (1 + a + a * c)) * (c * S) =
        S ^ 2 * (1 - K * (1 + c) * (1 + a * c)) + x * S * (a ^ 3 * c - (1 - a ^ 2)) := by ring
    rw [this]
    have : 0 ≤ S ^ 2 * (1 - K * (1 + c) * (1 + a * c)) :=
      mul_nonneg (sq_nonneg S) (by linarith)
    have : 0 ≤ x * S * (a ^ 3 * c - (1 - a ^ 2)) :=
      mul_nonneg (mul_nonneg hx hSpos.le) (by linarith)
    linarith
  have hi := affine_interp _ _ (c * S) D (by positivity) hD hDc e0 e1
  rw [rhs_eq]
  nlinarith [hi, lhs_le]

/-- The inflated-read theorem for any cap ratio c that clears both conditions. -/
theorem inflated_safe_of (b s : ℕ) (hp : LivePair b s) (c : ℝ) (hc : 0 < c)
    (h1 : KL b s * (1 + c) * (1 + aL * c) ≤ 1) (h2 : 1 - aL ^ 2 ≤ aL ^ 3 * c)
    (X Y B D : ℝ) (hX : 0 < X) (hY : 0 < Y) (hB : 0 ≤ B) (hD0 : 0 ≤ D)
    (hD : D ≤ c * (X + (1 - (b : ℝ) / 10000) * B)) :
    (1 - (s : ℝ) / 10000) * lane3 X Y aL 1 ((1 - (b : ℝ) / 10000) * B) D ≤ B := by
  obtain ⟨hb0, hb1, hs0, hs1⟩ := livePair_bounds b s hp
  have ha : (0 : ℝ) < aL := by unfold aL; norm_num
  have ha1 : aL ≤ 1 := by unfold aL; norm_num
  have hx : 0 ≤ (1 - (b : ℝ) / 10000) * B := mul_nonneg (by linarith) hB
  have hK0 := KL_nonneg b s hp
  have hKa : KL b s ≤ aL ^ 2 := by
    unfold KL
    have : (1 - (b : ℝ) / 10000) * (1 - (s : ℝ) / 10000) ≤ 1 := by nlinarith
    nlinarith [sq_nonneg aL]
  have key := inflated_key X _ D aL _ _ hX hx hD0 hD ha.le ha1 hK0 hKa hc h1 h2
  rw [lane3_eq X Y aL 1 _ D hX hY ha zero_le_one hx hD0]
  have hDen := laneDen_pos X aL 1 _ D hX ha.le zero_le_one hx hD0
  rw [mul_div_assoc', div_le_iff₀ hDen]
  have := mul_le_mul_of_nonneg_left key hB
  unfold KL at this
  nlinarith [this]

/-- **Target 42 (exact lane, no floors).** The cap is computed from the LIVE, post-front-run
    SOL reserve X + (1 − b)B (`carnage_execution.rs:264-279`). For every live pair, every
    B ≥ 0 and every Carnage buy 0 ≤ D ≤ c·(X + (1 − b)B), the attacker's P&L is still ≤ 0.
    So the exact maximum gain of component (B) under the shipped k = 54/25 is 0 (reached only
    at B = 0), not the documented +0.107-0.207% of spend. -/
theorem carnage_sandwich_inflated (b s : ℕ) (hp : LivePair b s) (X Y B D : ℝ) (hX : 0 < X)
    (hY : 0 < Y) (hB : 0 ≤ B) (hD0 : 0 ≤ D)
    (hD : D ≤ cL b s * (X + (1 - (b : ℝ) / 10000) * B)) :
    (1 - (s : ℝ) / 10000) * lane3 X Y aL 1 ((1 - (b : ℝ) / 10000) * B) D ≤ B := by
  obtain ⟨h1, h2, hc⟩ := live_cap_conditions b s hp
  exact inflated_safe_of b s hp _ hc h1 h2 X Y B D hX hY hB hD0 hD

/-- The old k = 2 cap ratio, c = f/2. -/
noncomputable def cK2 (b s : ℕ) : ℝ := ((b : ℝ) + s + 200) / 20000

/-- In the EXACT lane model even k = 2 with the inflated read leaves the attacker nothing: the
    documented residual exists only in the derivation's additive approximation. -/
theorem carnage_sandwich_inflated_k2 (b s : ℕ) (hp : LivePair b s) (X Y B D : ℝ) (hX : 0 < X)
    (hY : 0 < Y) (hB : 0 ≤ B) (hD0 : 0 ≤ D)
    (hD : D ≤ cK2 b s * (X + (1 - (b : ℝ) / 10000) * B)) :
    (1 - (s : ℝ) / 10000) * lane3 X Y aL 1 ((1 - (b : ℝ) / 10000) * B) D ≤ B := by
  have hc : KL b s * (1 + cK2 b s) * (1 + aL * cK2 b s) ≤ 1 ∧ 1 - aL ^ 2 ≤ aL ^ 3 * cK2 b s ∧
      0 < cK2 b s := by
    have h := hp
    unfold LivePair LowN HighN at h
    rcases h with ⟨hb, hs⟩ | ⟨hb, hs⟩ <;>
    rcases hb with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl | rfl <;>
    (simp only [KL, cK2, aL]; norm_num)
  obtain ⟨h1, h2, h3⟩ := hc
  exact inflated_safe_of b s hp _ h3 h1 h2 X Y B D hX hY hB hD0 hD

/-- The documented derivation's own (additive) model: fee-free sandwich gain vs friction f·B,
    victim D = c·(R + B) read from the inflated reserve. If c(2 + c) ≤ f (which is exactly the
    NS-1 build check, `capIneq`), the gain never exceeds the friction, for every B ≥ 0. -/
theorem inflated_additive (R Y B f c : ℝ) (hR : 0 < R) (hY : 0 < Y) (hB : 0 ≤ B) (hc : 0 ≤ c)
    (hf : c * (2 + c) ≤ f) : sandwich R Y B (c * (R + B)) ≤ f * B := by
  have hD : 0 ≤ c * (R + B) := by positivity
  rw [sandwich_eq R Y B _ hR hY hB hD]
  have hden : 0 < (R + B) ^ 2 + B * (c * (R + B)) := by positivity
  rw [div_le_iff₀ hden]
  have hcf : c ≤ f := by nlinarith
  have k1 : c * (2 + c) * R ≤ f * R := mul_le_mul_of_nonneg_right hf hR.le
  have k2 : c * (1 + c) * B ≤ f * (1 + c) * B := by
    have := mul_le_mul_of_nonneg_right hcf (by positivity : 0 ≤ (1 + c) * B); nlinarith
  have k3 : 0 ≤ B * (R + B) := by positivity
  have : B * (c * (R + B)) * (2 * R + B + c * (R + B)) =
      B * (R + B) * (c * (2 + c) * R + c * (1 + c) * B) := by ring
  rw [this]
  have : f * B * ((R + B) ^ 2 + B * (c * (R + B))) =
      B * (R + B) * (f * R + f * (1 + c) * B) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left (by linarith) k3

/-- The documented +0.128 / +0.357 SOL (0.107% / 0.207% of spend) at R = 1648.91 SOL are the
    figures for k = 2 (c = f/2), NOT for the shipped k = 54/25: with c = f/2 the same additive
    model gives a gain above friction of more than 0.1277 SOL (f = 14%, B = 53.02) and more
    than 0.3571 SOL (f = 20%, B = 73.16). -/
theorem k2_reproduces_documented_residual :
    sandwich (164891 / 100) 1 (5302 / 100) ((7 / 100) * (164891 / 100 + 5302 / 100))
        - (14 / 100) * (5302 / 100) > 1277 / 10000 ∧
    sandwich (164891 / 100) 1 (7316 / 100) ((1 / 10) * (164891 / 100 + 7316 / 100))
        - (20 / 100) * (7316 / 100) > 3571 / 10000 := by
  constructor
  · rw [sandwich_eq _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · rw [sandwich_eq _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- With the shipped k = 54/25 the additive model's residual is ≤ 0 at every live f ∈ [14%, 20%]
    (c = (25/54)f satisfies c(2 + c) ≤ f there). -/
theorem shipped_k_no_residual (R Y B f : ℝ) (hR : 0 < R) (hY : 0 < Y) (hB : 0 ≤ B)
    (hf0 : 0 ≤ f) (hf : f ≤ 2 / 10) :
    sandwich R Y B ((25 / 54 * f) * (R + B)) ≤ f * B :=
  inflated_additive R Y B f _ hR hY hB (by positivity) (by nlinarith)

/-! ## Target 89: user swaps below the exact threshold cannot be sandwiched -/

/-- At every live pair, a pool-side victim input of t = 7.648% of the input-side reserve
    satisfies the condition, and (on the user's SOL spend, after the user's own buy tax) so
    does 7.725%. -/
theorem user_threshold_live (b s : ℕ) (h : LivePair b s) :
    KL b s * (1 + 7648 / 100000) * (1 + aL * (7648 / 100000)) ≤ 1 ∧
    KL b s * (1 + (1 - (b : ℝ) / 10000) * (7725 / 100000)) *
      (1 + aL * ((1 - (b : ℝ) / 10000) * (7725 / 100000))) ≤ 1 := by
  unfold LivePair LowN HighN at h
  rcases h with ⟨hb, hs⟩ | ⟨hb, hs⟩ <;>
  rcases hb with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl | rfl <;>
  (unfold KL aL; norm_num)

/-- **Target 89, user buy.** A user buying D ≤ 7.725% of the pool's SOL reserve (measured on the
    user's SOL spend; the pool sees (1 − b)D) cannot be profitably sandwiched through the taxed
    lanes: for every front-run B ≥ 0 the attacker's SOL back is ≤ B. -/
theorem user_buy_safe_live (b s : ℕ) (hp : LivePair b s) (X Y B D : ℝ) (hX : 0 < X)
    (hY : 0 < Y) (hB : 0 ≤ B) (hD0 : 0 ≤ D) (hD : D ≤ 7725 / 100000 * X) :
    (1 - (s : ℝ) / 10000) *
      lane3 X Y aL 1 ((1 - (b : ℝ) / 10000) * B) ((1 - (b : ℝ) / 10000) * D) ≤ B := by
  obtain ⟨hb0, hb1, hs0, hs1⟩ := livePair_bounds b s hp
  obtain ⟨-, h1⟩ := user_threshold_live b s hp
  have ha : (0 : ℝ) < aL := by unfold aL; norm_num
  have hV : 0 ≤ (1 - (b : ℝ) / 10000) * D := mul_nonneg (by linarith) hD0
  have hVc : (1 - (b : ℝ) / 10000) * D ≤ ((1 - (b : ℝ) / 10000) * (7725 / 100000)) * X := by
    have := mul_le_mul_of_nonneg_left hD (by linarith : (0 : ℝ) ≤ 1 - (b : ℝ) / 10000)
    linarith
  have hc := cond_of_ratio X _ aL (KL b s) _ hX hV hVc ha.le (KL_nonneg b s hp) h1
  unfold KL at hc
  exact buy_sandwich_safe X Y aL _ _ B _ hX hY ha hb1 hs0 hs1 hb0 hB hV hc

/-- **Target 89, user sell.** A user selling V ≤ 7.648% of the pool's token reserve cannot be
    profitably sandwiched by an attacker holding tokens: tokens back ≤ tokens sold, every x. -/
theorem user_sell_safe_live (b s : ℕ) (hp : LivePair b s) (X Y x V : ℝ) (hX : 0 < X)
    (hY : 0 < Y) (hx : 0 ≤ x) (hV0 : 0 ≤ V) (hV : V ≤ 7648 / 100000 * X) :
    lane3 X Y aL ((1 - (b : ℝ) / 10000) * (1 - (s : ℝ) / 10000)) x V ≤ x := by
  obtain ⟨hb0, hb1, hs0, hs1⟩ := livePair_bounds b s hp
  obtain ⟨h1, -⟩ := user_threshold_live b s hp
  have ha : (0 : ℝ) < aL := by unfold aL; norm_num
  have hc := cond_of_ratio X V aL (KL b s) _ hX hV0 hV ha.le (KL_nonneg b s hp) h1
  unfold KL at hc
  exact sell_sandwich_safe X Y aL _ _ x V hX hY ha hb1.le hs1 hx hV0 hc

/-- The threshold is sharp to within 0.06 points: at 1%/11% a pool-side victim of 7.7% of depth
    IS profitably sandwiched (X = 10⁶, front-run x = 100 pool-side): gain > 0.09 for the buy
    sandwich and > 0.09 tokens for the sell sandwich. -/
theorem user_threshold_sharp :
    (1 - (1100 : ℝ) / 10000) * lane3 (10 ^ 6) 1 aL 1 100 77000 > 100 / (1 - 100 / 10000) + 9 / 100 ∧
    lane3 (10 ^ 6) 1 aL ((1 - 100 / 10000) * (1 - 1100 / 10000)) 100 77000 > 100 + 9 / 100 := by
  have ha : (0 : ℝ) < aL := by unfold aL; norm_num
  constructor
  · rw [lane3_eq _ _ _ _ _ _ (by norm_num) (by norm_num) ha (by norm_num) (by norm_num)
      (by norm_num)]
    unfold laneDen aL; norm_num
  · rw [lane3_eq _ _ _ _ _ _ (by norm_num) (by norm_num) ha (by norm_num) (by norm_num)
      (by norm_num)]
    unfold laneDen aL; norm_num

end FffProofs.Maths

/- Target 30: what a taxed buy and a taxed sell deliver, as a closed formula with an explicit
   rounding bound. Lane glue by reading (see MathsTax.lean header); the helpers are the live ones
   (`buy_lane_live`, `sell_lane_live`).

   Closed forms (D = 10000, b/s = buy/sell tax bps, φ = LP fee bps, pool (r_in, r_out)):
     buy  `a` SOL:    tokens ≈ g(E),            E = a·(D−b)·(D−φ)/D²
     sell `q` tokens: SOL    ≈ (1 − s/D)·g(E),  E = q·(D−φ)/D
   where g(t) = r_out·t/(r_in + t) is the constant-product output curve.
   The live result differs from the closed form by less than 1 raw output unit plus r_out/r_in
   (the spot value of one raw input unit): the floors move the effective input by < 1 raw unit
   and the output by < 1. -/
import FffProofs.MathsTax
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Cast.Order.Field

namespace FffProofs.Maths

/-- Floor division as a rational, from below: n/d − 1 < ⌊n/d⌋ ≤ n/d. -/
theorem floor_bounds (n d : Nat) (hd : 0 < d) :
    (n : ℚ) / d - 1 < ((n / d : Nat) : ℚ) ∧ ((n / d : Nat) : ℚ) ≤ (n : ℚ) / d := by
  refine ⟨?_, Nat.cast_div_le⟩
  have h := Nat.div_add_mod n d
  have hm := Nat.mod_lt n hd
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have : (n : ℚ) = d * ((n / d : Nat) : ℚ) + ((n % d : Nat) : ℚ) := by exact_mod_cast h.symm
  rw [this, add_div, mul_div_cancel_left₀ _ (ne_of_gt hdq)]
  have : ((n % d : Nat) : ℚ) / d < 1 := by
    rw [div_lt_one hdq]; exact_mod_cast hm
  linarith

/-- The curve g(t) = R·t/(r + t). -/
noncomputable def g (r R t : ℚ) : ℚ := R * t / (r + t)

/-- g is increasing and its slope is at most R/r. -/
theorem g_diff (r R s t : ℚ) (hr : 0 < r) (hR : 0 ≤ R) (ht : 0 ≤ t) (hts : t ≤ s) :
    0 ≤ g r R s - g r R t ∧ g r R s - g r R t ≤ (s - t) * (R / r) := by
  unfold g
  have h1 : 0 < r + t := by linarith
  have h2 : 0 < r + s := by linarith
  have key : R * s / (r + s) - R * t / (r + t) = R * r * (s - t) / ((r + s) * (r + t)) := by
    field_simp; ring
  rw [key]
  constructor
  · apply div_nonneg _ (by positivity)
    apply mul_nonneg (mul_nonneg hR hr.le); linarith
  · rw [div_le_iff₀ (by positivity)]
    have : r * r ≤ (r + s) * (r + t) := by nlinarith
    have hst : 0 ≤ s - t := by linarith
    calc R * r * (s - t) = (s - t) * (R / r) * (r * r) := by field_simp
      _ ≤ (s - t) * (R / r) * ((r + s) * (r + t)) := by
        apply mul_le_mul_of_nonneg_left this; positivity

/-- Lower and upper bound of g between nearby points. -/
theorem g_near (r R e E : ℚ) (hr : 0 < r) (hR : 0 ≤ R) (he : 0 ≤ e) (hE : 0 ≤ E)
    (h1 : E - 1 < e) (h2 : e < E + 1) :
    g r R E - R / r < g r R e ∧ g r R e < g r R E + R / r ∨ R = 0 := by
  rcases eq_or_lt_of_le hR with h0 | hRp
  · right; exact h0.symm
  left
  have hq : 0 < R / r := div_pos hRp hr
  rcases le_total e E with hle | hle
  · obtain ⟨a, b⟩ := g_diff r R E e hr hR he hle
    obtain ⟨c, -⟩ := g_diff r R E e hr hR he hle
    constructor
    · have : (E - e) * (R / r) < 1 * (R / r) := by
        apply mul_lt_mul_of_pos_right _ hq; linarith
      linarith
    · linarith
  · obtain ⟨a, b⟩ := g_diff r R e E hr hR hE hle
    constructor
    · linarith
    · have : (e - E) * (R / r) < 1 * (R / r) := by
        apply mul_lt_mul_of_pos_right _ hq; linarith
      linarith

/-- **Target 30 (buy).** For any SOL amount `a`, buy tax `b` ≤ 10000, LP fee `φ` ≤ 10000 and
    pool (r_in > 0, r_out), the tokens the live lane delivers are within 1 + r_out/r_in raw units
    of the closed form g(a·(10000−b)·(10000−φ)/10000²). -/
theorem buy_closed_form (b φ rIn rOut a : Nat) (hb : b ≤ 10000) (hφ : φ ≤ 10000) (hr : 0 < rIn) :
    let E : ℚ := (a : ℚ) * (10000 - b) * (10000 - φ) / 10000 ^ 2
    g rIn rOut E - 1 - (rOut : ℚ) / rIn < (buyOut b φ rIn rOut a : ℚ) ∧
      (buyOut b φ rIn rOut a : ℚ) < g rIn rOut E + (rOut : ℚ) / rIn + 1 := by
  intro E
  have hrq : (0 : ℚ) < rIn := by exact_mod_cast hr
  -- after tax: x = a − ⌊a·b/D⌋, so a(D−b)/D ≤ x < a(D−b)/D + 1
  set x := netN a b with hx
  have hxlo : (a : ℚ) * (10000 - b) / 10000 ≤ x ∧ (x : ℚ) < (a : ℚ) * (10000 - b) / 10000 + 1 := by
    obtain ⟨l, u⟩ := floor_bounds (a * b) 10000 (by norm_num)
    have hle : a * b / 10000 ≤ a := Nat.div_le_of_le_mul (by nlinarith)
    have : (x : ℚ) = a - ((a * b / 10000 : Nat) : ℚ) := by
      rw [hx]; unfold netN taxN; push_cast [hle]; ring
    rw [this]; push_cast at l u
    constructor <;> [skip; skip] <;> (rw [mul_sub, sub_div]; ring_nf; ring_nf at l u; linarith)
  -- after the LP fee: e = ⌊x(D−φ)/D⌋
  set e := effN x φ with he
  obtain ⟨el, eu⟩ := floor_bounds (x * (10000 - φ)) 10000 (by norm_num)
  have hφq : ((10000 - φ : Nat) : ℚ) = 10000 - φ := by push_cast [hφ]; ring
  have hfac : (0 : ℚ) ≤ (10000 - φ) / 10000 := by
    apply div_nonneg _ (by norm_num); have : (φ : ℚ) ≤ 10000 := by exact_mod_cast hφ
    linarith
  have hfac1 : (10000 - (φ : ℚ)) / 10000 ≤ 1 := by
    rw [div_le_one (by norm_num)]; have : (0 : ℚ) ≤ φ := by positivity
    linarith
  have hE : E = (a : ℚ) * (10000 - b) / 10000 * ((10000 - φ) / 10000) := by
    simp only [E]; ring
  have hE1 : E - 1 < e := by
    have : ((e : Nat) : ℚ) > (x : ℚ) * ((10000 - φ) / 10000) - 1 := by
      rw [he]; unfold effN; push_cast at el ⊢; rw [hφq] at el; linarith [show
        (x : ℚ) * (10000 - φ) / 10000 = (x : ℚ) * ((10000 - φ) / 10000) by ring]
    rw [hE]
    nlinarith [hxlo.1, hfac]
  have hE2 : (e : ℚ) < E + 1 := by
    have : ((e : Nat) : ℚ) ≤ (x : ℚ) * ((10000 - φ) / 10000) := by
      rw [he]; unfold effN; push_cast at eu ⊢; rw [hφq] at eu
      linarith [show (x : ℚ) * (10000 - φ) / 10000 = (x : ℚ) * ((10000 - φ) / 10000) by ring]
    rw [hE]
    have := hxlo.2
    nlinarith [hfac, hfac1]
  have hE0 : 0 ≤ E := by
    rw [hE]; apply mul_nonneg _ hfac
    apply div_nonneg _ (by norm_num); apply mul_nonneg (Nat.cast_nonneg _)
    have : (b : ℚ) ≤ 10000 := by exact_mod_cast hb
    linarith
  -- the curve, then its floor
  have hout : buyOut b φ rIn rOut a = rOut * e / (rIn + e) := by
    unfold buyOut outN; rfl
  obtain ⟨ol, ou⟩ := floor_bounds (rOut * e) (rIn + e) (by omega)
  rw [hout]
  have hg : (rOut * e : Nat) / ((rIn + e : Nat) : ℚ) = g rIn rOut e := by
    unfold g; push_cast; ring
  rw [hg] at ol ou
  rcases g_near rIn rOut e E hrq (Nat.cast_nonneg _) (Nat.cast_nonneg _) hE0 hE1 hE2 with
    ⟨g1, g2⟩ | h0
  · constructor <;> linarith
  · have hz : rOut = 0 := by exact_mod_cast h0
    have : rOut * e / (rIn + e) = 0 := by simp [hz]
    rw [this]; unfold g; simp [hz]

/-- **Target 30 (sell).** For any token amount `q`, sell tax `s` ≤ 10000, LP fee `φ` ≤ 10000
    and pool (r_in > 0 tokens, r_out SOL), the SOL the live lane nets the user is within
    1 + r_out/r_in raw units of (1 − s/10000) · g(q·(10000−φ)/10000). -/
theorem sell_closed_form (s φ rIn rOut q : Nat) (hs : s ≤ 10000) (hφ : φ ≤ 10000) (hr : 0 < rIn) :
    let E : ℚ := (q : ℚ) * (10000 - φ) / 10000
    (1 - (s : ℚ) / 10000) * g rIn rOut E - 1 - (rOut : ℚ) / rIn < (sellNet s φ rIn rOut q : ℚ) ∧
      (sellNet s φ rIn rOut q : ℚ) < (1 - (s : ℚ) / 10000) * g rIn rOut E + 1 + (rOut : ℚ) / rIn := by
  intro E
  have hrq : (0 : ℚ) < rIn := by exact_mod_cast hr
  set e := effN q φ with he
  obtain ⟨el, eu⟩ := floor_bounds (q * (10000 - φ)) 10000 (by norm_num)
  have hφq : ((10000 - φ : Nat) : ℚ) = 10000 - φ := by push_cast [hφ]; ring
  have hE1 : E - 1 < e := by
    rw [he]; unfold effN; push_cast at el ⊢; rw [hφq] at el; simp only [E]; linarith
  have hE2 : (e : ℚ) < E + 1 := by
    rw [he]; unfold effN; push_cast at eu ⊢; rw [hφq] at eu; simp only [E]; linarith
  have hE0 : 0 ≤ E := by
    simp only [E]; apply div_nonneg _ (by norm_num); apply mul_nonneg (Nat.cast_nonneg _)
    have : (φ : ℚ) ≤ 10000 := by exact_mod_cast hφ
    linarith
  set G := outN rIn rOut e with hG
  obtain ⟨ol, ou⟩ := floor_bounds (rOut * e) (rIn + e) (by omega)
  have hg : (rOut * e : Nat) / ((rIn + e : Nat) : ℚ) = g rIn rOut e := by
    unfold g; push_cast; ring
  rw [hg] at ol ou
  have hGq : (G : ℚ) = ((rOut * e / (rIn + e) : Nat) : ℚ) := by rw [hG]; rfl
  -- net = G − ⌊G·s/D⌋ ∈ [G(1 − s/D), G(1 − s/D) + 1)
  obtain ⟨tl, tu⟩ := floor_bounds (G * s) 10000 (by norm_num)
  have hle : G * s / 10000 ≤ G := Nat.div_le_of_le_mul (by nlinarith)
  have hnet : (sellNet s φ rIn rOut q : ℚ) = G - ((G * s / 10000 : Nat) : ℚ) := by
    unfold sellNet netN taxN; rw [← hG, Nat.cast_sub hle]
  push_cast at tl tu
  have hs1 : 0 ≤ 1 - (s : ℚ) / 10000 := by
    have : (s : ℚ) ≤ 10000 := by exact_mod_cast hs
    linarith
  have hs2 : 1 - (s : ℚ) / 10000 ≤ 1 := by
    have : (0 : ℚ) ≤ s := Nat.cast_nonneg _
    linarith
  rw [hnet]
  have nl : (G : ℚ) * (1 - s / 10000) ≤ G - ((G * s / 10000 : Nat) : ℚ) := by linarith
  have nu : G - ((G * s / 10000 : Nat) : ℚ) < (G : ℚ) * (1 - s / 10000) + 1 := by linarith
  rw [← hGq] at ol ou
  rcases g_near rIn rOut e E hrq (Nat.cast_nonneg _) (Nat.cast_nonneg _) hE0 hE1 hE2 with
    ⟨g1, g2⟩ | h0
  · have hRr : 0 ≤ (rOut : ℚ) / rIn := by positivity
    constructor
    · -- G > g(E) − R/r − 1, times (1 − s/D) ∈ [0,1]
      have : (G : ℚ) > g rIn rOut E - (rOut : ℚ) / rIn - 1 := by linarith
      nlinarith
    · have : (G : ℚ) < g rIn rOut E + (rOut : ℚ) / rIn := by linarith
      nlinarith
  · have hz : (rOut : ℚ) = 0 := h0
    have : g rIn rOut e = 0 := by unfold g; rw [hz]; simp
    have hG0 : (G : ℚ) = 0 := by
      have : (G : ℚ) ≤ 0 := by linarith
      linarith [show (0 : ℚ) ≤ G from Nat.cast_nonneg _]
    have : g rIn rOut E = 0 := by unfold g; rw [hz]; simp
    rw [this, hz]; simp
    constructor <;> nlinarith

/-! Sanity: a concrete buy and sell. -/

/-- 1 SOL (10^9 lamports) into a 100 SOL / 10^12-raw-token pool at 3% buy tax and 1% LP fee: the live lane
    gives 9,511,659,533 raw token units; the closed form gives 9,511,659,533.4998. -/
theorem buy_example : buyOut 300 100 100000000000 1000000000000 1000000000 = 9511659533 := by
  decide

end FffProofs.Maths

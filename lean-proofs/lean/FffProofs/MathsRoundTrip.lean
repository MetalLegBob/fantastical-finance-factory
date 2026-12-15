/- Target 37: the compounded round-trip figures of canon 01 items 21-22, as exact rationals.

   Ignoring price impact, a round trip keeps the fraction (1 − b)(1 − φ)²(1 − s) of the SOL put
   in: tax b on SOL in, the LP fee φ = 1% on each leg, tax s on SOL out (canon 01 items 7, 8, 13;
   live LP fee 100 bps). The loss is L(b, s) = 1 − (1 − b)(0.99)²(1 − s), with b and s from the
   live rate sets (Epoch.lean): LOW ∈ {1, 2, 3, 4}% and HIGH ∈ {11, 12, 13, 14}%.
   - Same token in one epoch: one LOW and one HIGH (target 31).
   - Cross-token, cheap route: both LOW. Expensive route: both HIGH.
   The vault leg (ZIG ↔ MOTION ↔ ZAG) adds no tax; it loses only amount mod 100 raw units,
   which is excluded here. -/
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith

namespace FffProofs.Maths

/-- Round-trip loss, in exact rationals (bps inputs). -/
def loss (b s : ℚ) : ℚ := 1 - (1 - b / 10000) * (99 / 100) ^ 2 * (1 - s / 10000)

def LOWs : List ℚ := [100, 200, 300, 400]
def HIGHs : List ℚ := [1100, 1200, 1300, 1400]

/-- Same token: min 13.643389%, max 19.082944% (canon: 13.6-19.1% ✓). The extremes are exact. -/
theorem same_token_range :
    (∀ l ∈ LOWs, ∀ h ∈ HIGHs, 13643389 / 100000000 ≤ loss l h ∧ loss l h ≤ 298171 / 1562500) ∧
    loss 100 1100 = 13643389 / 100000000 ∧ loss 400 1400 = 298171 / 1562500 ∧
    loss 1100 100 = loss 100 1100 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l hl h hh
    simp only [LOWs, HIGHs, List.mem_cons, List.not_mem_nil, or_false] at hl hh
    rcases hl with rfl | rfl | rfl | rfl <;> rcases hh with rfl | rfl | rfl | rfl <;>
      (unfold loss; norm_num)
  all_goals (unfold loss; norm_num)

/-- Cross-token cheap route (both LOW): 3.940399% to 9.673984% (canon 3.9-9.7% ✓). -/
theorem cross_cheap_range :
    (∀ x ∈ LOWs, ∀ y ∈ LOWs, 3940399 / 100000000 ≤ loss x y ∧ loss x y ≤ 37789 / 390625) ∧
    loss 100 100 = 3940399 / 100000000 ∧ loss 400 400 = 37789 / 390625 := by
  refine ⟨?_, ?_, ?_⟩
  · intro l hl h hh
    simp only [LOWs, List.mem_cons, List.not_mem_nil, or_false] at hl hh
    rcases hl with rfl | rfl | rfl | rfl <;> rcases hh with rfl | rfl | rfl | rfl <;>
      (unfold loss; norm_num)
  all_goals (unfold loss; norm_num)

/-- Cross-token expensive route (both HIGH): 22.366279% to 27.511804% (canon 22.4-27.5% ✓). -/
theorem cross_expensive_range :
    (∀ x ∈ HIGHs, ∀ y ∈ HIGHs, 22366279 / 100000000 ≤ loss x y ∧ loss x y ≤ 6877951 / 25000000) ∧
    loss 1100 1100 = 22366279 / 100000000 ∧ loss 1400 1400 = 6877951 / 25000000 := by
  refine ⟨?_, ?_, ?_⟩
  · intro l hl h hh
    simp only [HIGHs, List.mem_cons, List.not_mem_nil, or_false] at hl hh
    rcases hl with rfl | rfl | rfl | rfl <;> rcases hh with rfl | rfl | rfl | rfl <;>
      (unfold loss; norm_num)
  all_goals (unfold loss; norm_num)

/-- Compounding always loses less than the additive sum b + s + 2φ (canon item 21's ≈14-20%). -/
theorem compounded_lt_additive (b s : ℚ) (hb : 0 < b) (hb' : b ≤ 10000) (hs : 0 < s)
    (hs' : s ≤ 10000) : loss b s < (b + s + 200) / 10000 := by
  unfold loss; nlinarith [mul_pos hb hs]

end FffProofs.Maths

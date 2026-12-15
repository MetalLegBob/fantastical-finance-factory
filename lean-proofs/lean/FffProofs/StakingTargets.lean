/- Staking targets 3 (maths), 5 and 8, on the LIVE `update_rewards`
   (programs/staking/src/helpers/math.rs:43-89 at 09fa2c6fc, called by claim, stake and unstake).

   The per-epoch accumulator step r = floor(pending × 10^18 / total_staked) is written inline in
   the live handler programs/staking/src/instructions/update_cumulative.rs:85-95. The theorems in
   this file take r as a formula (`rpt` below). The handler is now machine-translated too
   (`UpdateCumulative.lean`), where `handler_ok_inv` proves it computes exactly this formula. (The helper `add_to_cumulative` computes the
   same r but is NOT called by any live instruction.) -/
import FffProofs.StakingSpec
import Mathlib.Tactic.Linarith
open Aeneas Aeneas.Std Result fff_staking

namespace FffProofs.Staking

/-- One epoch's increment to the accumulator: floor(pending × 10^18 / total_staked). -/
def rpt (p T : Nat) : Nat := p * P / T

theorem bal_mul_rpt_le (b p T : Nat) (h : b ≤ T) : b * rpt p T ≤ p * P := by
  unfold rpt
  rcases Nat.eq_zero_or_pos T with hT | hT
  · simp [hT]
  · calc b * (p * P / T) ≤ T * (p * P / T) := Nat.mul_le_mul_right _ h
      _ ≤ p * P := Nat.mul_div_le (p * P) T

/-- Over any run of epochs in which the balance b was part of total_staked:
    b × (accumulator growth) ≤ (lamports finalised in those epochs) × 10^18. -/
theorem bal_mul_sum_le (b : Nat) (es : List (Nat × Nat)) (h : ∀ e ∈ es, b ≤ e.2) :
    b * (es.map (fun e => rpt e.1 e.2)).sum ≤ (es.map Prod.fst).sum * P := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := bal_mul_rpt_le b e.1 e.2 (h e (by simp))
    have h2 := ih (fun x hx => h x (by simp [hx]))
    nlinarith

/-! ## Target 8: a position can never be bricked by overflow -/

/-- Suppose the accumulator has grown, since this user's checkpoint, by exactly the per-epoch
    increments of the epochs `es` (each `(pending, total_staked)`), and the user's balance was
    part of total_staked in each of them. Then as long as rewards_earned plus the lamports
    finalised in those epochs fits in a u64 (≈ 18.4 billion SOL), `update_rewards` cannot fail
    on arithmetic: it succeeds and credits exactly floor(balance × growth / 10^18).
    (Assumes the clock read returns `Ok(c)`, for any c.) -/
theorem update_rewards_never_overflows (pool : state.stake_pool.StakePool)
    (user : state.user_stake.UserStake) (c : anchor_lang.Clock)
    (hclk : anchor_lang.Clock.get = ok (.Ok c))
    (es : List (Nat × Nat))
    (hdelta : pool.rewards_per_token_stored.val
                = user.rewards_per_token_paid.val + (es.map (fun e => rpt e.1 e.2)).sum)
    (hbal : ∀ e ∈ es, user.staked_balance.val ≤ e.2)
    (hfunds : user.rewards_earned.val + (es.map Prod.fst).sum ≤ U64.max) :
    ∃ e : U64,
      helpers.math.update_rewards pool user =
        ok (.Ok (), { user with rewards_per_token_paid := pool.rewards_per_token_stored,
                                rewards_earned := e, last_update_slot := c.slot }) ∧
      e.val = user.rewards_earned.val
              + user.staked_balance.val * (es.map (fun e => rpt e.1 e.2)).sum / P := by
  set S := (es.map (fun e => rpt e.1 e.2)).sum
  set F := (es.map Prod.fst).sum
  have hkey := bal_mul_sum_le user.staked_balance.val es hbal
  have hsub : pool.rewards_per_token_stored.val - user.rewards_per_token_paid.val = S := by
    omega
  have hF : F ≤ 18446744073709551615 := by rw [U64.max_eq] at hfunds; omega
  have hdiv : user.staked_balance.val * S / P ≤ F :=
    Nat.div_le_of_le_mul (by rw [Nat.mul_comm P F]; exact hkey)
  obtain ⟨e, he, hev⟩ := update_rewards_spec pool user c hclk (by omega)
    (by rw [hsub, U128.max_eq]
        calc user.staked_balance.val * S ≤ F * P := hkey
          _ ≤ 18446744073709551615 * P := Nat.mul_le_mul_right _ hF
          _ ≤ _ := by norm_num)
    (by rw [hsub]; omega)
  exact ⟨e, he, by rw [hev, hsub]⟩

/-! ## Target 5 (first half): no epoch is ever paid twice -/

/-- Once a user's checkpoint equals the accumulator (which is exactly what a successful
    `update_rewards` leaves behind), calling `update_rewards` again credits nothing: the only
    field that changes is `last_update_slot`. -/
theorem update_rewards_no_double_pay (pool : state.stake_pool.StakePool)
    (user : state.user_stake.UserStake) (c : anchor_lang.Clock)
    (hclk : anchor_lang.Clock.get = ok (.Ok c))
    (h : user.rewards_per_token_paid = pool.rewards_per_token_stored) :
    helpers.math.update_rewards pool user =
      ok (.Ok (), { user with last_update_slot := c.slot }) := by
  have hz : pool.rewards_per_token_stored.val - user.rewards_per_token_paid.val = 0 := by
    rw [h]; simp
  obtain ⟨e, he, hev⟩ := update_rewards_spec pool user c hclk (by rw [h])
    (by rw [hz]; simp) (by rw [hz]; simp; exact u64_le _ |>.trans (by simp [U64.max_eq]))
  have heq : e = user.rewards_earned := UScalar.eq_of_val_eq (by rw [hev, hz]; simp)
  rw [he, heq, ← h]

/-! ## Target 3 (maths): one epoch never credits more than was deposited -/

/-- If the stakers' balances add up to at most total_staked, the sum over stakers of
    floor(balance × r / 10^18), with r = floor(pending × 10^18 / total_staked), is ≤ pending.
    The dead stake's share and all flooring dust stay in escrow. -/
theorem epoch_payout_le_deposit (p T : Nat) (bs : List Nat) (h : bs.sum ≤ T) :
    (bs.map (fun b => b * rpt p T / P)).sum ≤ p := by
  have hfloor : ∀ l : List Nat, (l.map (fun b => b * rpt p T / P)).sum * P ≤ l.sum * rpt p T := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih =>
      simp only [List.map_cons, List.sum_cons, Nat.add_mul]
      have := Nat.div_mul_le_self (b * rpt p T) P
      linarith
  have h1 := hfloor bs
  have h2 : bs.sum * rpt p T ≤ p * P := bal_mul_rpt_le _ _ _ h
  have : (bs.map (fun b => b * rpt p T / P)).sum * P ≤ p * P := le_trans h1 h2
  exact Nat.le_of_mul_le_mul_right this (by norm_num)

/-! ## Target 5 (second half): lifetime payout ≤ pro-rata share -/

theorem bal_rpt_sum_le_q (b : Nat) (es : List (Nat × Nat)) (hT : ∀ e ∈ es, 0 < e.2) :
    ((b * (es.map (fun e => rpt e.1 e.2)).sum : Nat) : ℚ)
      ≤ (es.map (fun e => (b * e.1 : ℚ) / e.2)).sum * P := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have he : 0 < e.2 := hT e (by simp)
    have ih' := ih (fun x hx => hT x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, Nat.mul_add, Nat.cast_add, add_mul] at ih' ⊢
    have hr : ((b * rpt e.1 e.2 : Nat) : ℚ) ≤ (b * e.1 : ℚ) / e.2 * P := by
      have hTq : (0 : ℚ) < e.2 := by exact_mod_cast he
      have h1 : rpt e.1 e.2 * e.2 ≤ e.1 * P := Nat.div_mul_le_self _ _
      rw [div_mul_eq_mul_div, le_div_iff₀ hTq]
      have : ((b * rpt e.1 e.2 * e.2 : Nat) : ℚ) ≤ ((b * (e.1 * P)) : Nat) := by
        exact_mod_cast (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h1)
      push_cast at this ⊢; linarith
    linarith

/-- A credit for one stretch of epochs at a constant balance b, floor(b × growth / 10^18), is at
    most the user's exact pro-rata share Σ b × pending_e / total_staked_e (as rationals). Summing
    over a user's stretches bounds their lifetime payout by their pro-rata share of every
    deposit finalised while they were staked. -/
theorem credit_le_pro_rata (b : Nat) (es : List (Nat × Nat)) (hT : ∀ e ∈ es, 0 < e.2) :
    ((b * (es.map (fun e => rpt e.1 e.2)).sum / P : Nat) : ℚ)
      ≤ (es.map (fun e => (b * e.1 : ℚ) / e.2)).sum := by
  have hP : (0 : ℚ) < P := by norm_num
  have hfl : ((b * (es.map (fun e => rpt e.1 e.2)).sum / P : Nat) : ℚ)
      ≤ ((b * (es.map (fun e => rpt e.1 e.2)).sum : Nat) : ℚ) / P := by
    rw [le_div_iff₀ hP]; exact_mod_cast Nat.div_mul_le_self _ _
  refine le_trans hfl ?_
  rw [div_le_iff₀ hP]
  exact bal_rpt_sum_le_q b es hT

end FffProofs.Staking

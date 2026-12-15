/- Spec layer for the live staking reward maths (programs/staking/src/helpers/math.rs, 09fa2c6fc):
   exactly what `add_to_cumulative` and `update_rewards` do, as formulas on natural numbers.
   PRECISION = 10^18. The only assumption about `Clock::get` (opaque) is, where stated, that the
   call returns (Ok or Err); its value is unconstrained. -/
import FffProofs.Lemmas
import FffStaking.Funs
open Aeneas Aeneas.Std Result fff_staking

namespace FffProofs.Staking

abbrev P : Nat := 1000000000000000000

theorem precision_val : constants.PRECISION.val = P := by simp [constants.PRECISION]

theorem u64_le (x : U64) : x.val ≤ 18446744073709551615 := by
  have := x.hmax; simp [UScalarTy.numBits] at this; omega

@[simp] theorem res_branch_ok {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T E)
      = ok (.Continue v) := rfl

@[simp] theorem res_branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E)
      = ok (.Break (.Err e)) := rfl

@[simp] theorem ok_or_none' {T E : Type} (e : E) :
    core.option.Option.ok_or (none : Option T) e = ok (.Err e) := rfl

@[simp] theorem from_residual_staking {T : Type} (e : errors.StakingError) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      anchor_lang.error.Error.Insts.CoreConvertFromStakingError (.Err e)
      = ok (.Err ()) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    anchor_lang.error.Error.Insts.CoreConvertFromStakingError.from]

@[simp] theorem from_residual_same {T : Type} (e : anchor_lang.error.Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame anchor_lang.error.Error) (.Err e)
      = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem stk_try_from_eq_of_le (x : U128) (h : x.val ≤ U64.max) :
    fff_staking.U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from x
      = ok (.Ok (UScalar.cast .U64 x)) := by
  simp [fff_staking.U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
    core.num.tryFromUScalar, h]

theorem stk_try_from_eq_of_gt (x : U128) (h : ¬ x.val ≤ U64.max) :
    fff_staking.U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from x
      = ok (.Err ()) := by
  simp [fff_staking.U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
    core.num.tryFromUScalar, h]

theorem U64.checked_add_of_le (x y : U64) (h : x.val + y.val ≤ U64.max) :
    ∃ z, U64.checked_add x y = some z ∧ z.val = x.val + y.val := by
  have := U64.checked_add_bv_spec x y
  split at this
  · rename_i z hz; exact ⟨z, hz, this.2.1⟩
  · omega

theorem U64.checked_add_some (x y z : U64) (h : U64.checked_add x y = some z) :
    z.val = x.val + y.val := by
  have := U64.checked_add_bv_spec x y
  rw [h] at this; exact this.2.1

theorem U64.checked_add_none (x y : U64) (h : U64.checked_add x y = none) :
    U64.max < x.val + y.val := by
  have := U64.checked_add_bv_spec x y
  rw [h] at this; exact this

theorem U128.checked_add_none (x y : U128) (h : U128.checked_add x y = none) :
    U128.max < x.val + y.val := by
  have := U128.checked_add_bv_spec x y
  rw [h] at this; exact this

/-! ## `add_to_cumulative` — DEAD CODE ON-CHAIN

No live instruction calls this helper (its doc comment says Epoch calls it via CPI; at 09fa2c6fc
the live epoch step is written inline in instructions/update_cumulative.rs:85-104, with the same
formula but clearing `pending_rewards` even when total_staked = 0). This spec is kept because it
is correct about the helper, but NO target is proven from it. -/

/-- When there is something to distribute and someone staked, and the two adds fit, it adds
    floor(pending × 10^18 / total_staked) to the accumulator, moves pending to 0, and returns
    the amount distributed. The `pending × 10^18` product can never overflow. -/
theorem add_to_cumulative_spec (pool : state.stake_pool.StakePool)
    (hp : pool.pending_rewards.val ≠ 0) (hT : pool.total_staked.val ≠ 0)
    (hS : pool.rewards_per_token_stored.val + pool.pending_rewards.val * P / pool.total_staked.val
            ≤ U128.max)
    (hD : pool.total_distributed.val + pool.pending_rewards.val ≤ U64.max) :
    ∃ s : U128, ∃ d : U64,
      helpers.math.add_to_cumulative pool =
        ok (.Ok pool.pending_rewards,
          { pool with rewards_per_token_stored := s, pending_rewards := 0#u64,
                      total_distributed := d }) ∧
      s.val = pool.rewards_per_token_stored.val
                + pool.pending_rewards.val * P / pool.total_staked.val ∧
      d.val = pool.total_distributed.val + pool.pending_rewards.val := by
  have hp' : pool.pending_rewards ≠ 0#u64 := by intro h; apply hp; simp [h]
  have hT' : pool.total_staked ≠ 0#u64 := by intro h; apply hT; simp [h]
  have hPv := u64_le pool.pending_rewards
  have hPc : (UScalar.cast .U128 pool.pending_rewards).val = pool.pending_rewards.val :=
    U64.cast_U128_val_eq _
  have hTc : (UScalar.cast .U128 pool.total_staked).val = pool.total_staked.val :=
    U64.cast_U128_val_eq _
  obtain ⟨m, hm, hmv⟩ := U128.checked_mul_of_le (UScalar.cast .U128 pool.pending_rewards)
    constants.PRECISION (by rw [hPc, precision_val, U128.max_eq]; simp only [P]; omega)
  obtain ⟨q, hq, hqv⟩ := U128.checked_div_of_ne m (UScalar.cast .U128 pool.total_staked)
    (by rw [hTc]; exact hT)
  have hqv' : q.val = pool.pending_rewards.val * P / pool.total_staked.val := by
    rw [hqv, hmv, hPc, precision_val, hTc]
  obtain ⟨s, hs, hsv⟩ := U128.checked_add_of_le pool.rewards_per_token_stored q
    (by rw [hqv']; exact hS)
  obtain ⟨d, hd, hdv⟩ := U64.checked_add_of_le pool.total_distributed pool.pending_rewards hD
  refine ⟨s, d, ?_, by rw [hsv, hqv'], hdv⟩
  unfold helpers.math.add_to_cumulative
  simp only [hp', hT', ite_false, lift, bind_ok, hm, hq, hs, hd,
    core.option.Option.ok_or_some, res_branch_ok]

/-! ## `update_rewards` (called before every balance change, and on claim) -/

/-- If the clock read returns `Ok(c)`, the checkpoint is ≤ the accumulator, and the two results
    fit, it credits exactly floor(balance × (accumulator − checkpoint) / 10^18) to
    `rewards_earned`, moves the checkpoint up to the accumulator, and changes nothing else
    except `last_update_slot`. -/
theorem update_rewards_spec (pool : state.stake_pool.StakePool)
    (user : state.user_stake.UserStake) (c : anchor_lang.Clock)
    (hclk : anchor_lang.Clock.get = ok (.Ok c))
    (hpaid : user.rewards_per_token_paid.val ≤ pool.rewards_per_token_stored.val)
    (hmul : user.staked_balance.val
              * (pool.rewards_per_token_stored.val - user.rewards_per_token_paid.val) ≤ U128.max)
    (hadd : user.rewards_earned.val + user.staked_balance.val
              * (pool.rewards_per_token_stored.val - user.rewards_per_token_paid.val) / P
            ≤ U64.max) :
    ∃ e : U64,
      helpers.math.update_rewards pool user =
        ok (.Ok (), { user with rewards_per_token_paid := pool.rewards_per_token_stored,
                                rewards_earned := e, last_update_slot := c.slot }) ∧
      e.val = user.rewards_earned.val + user.staked_balance.val
              * (pool.rewards_per_token_stored.val - user.rewards_per_token_paid.val) / P := by
  have hBc : (UScalar.cast .U128 user.staked_balance).val = user.staked_balance.val :=
    U64.cast_U128_val_eq _
  obtain ⟨d, hd, hdv⟩ := U128.checked_sub_of_le pool.rewards_per_token_stored
    user.rewards_per_token_paid hpaid
  obtain ⟨m, hm, hmv⟩ := U128.checked_mul_of_le (UScalar.cast .U128 user.staked_balance) d
    (by rw [hBc, hdv]; exact hmul)
  obtain ⟨q, hq, hqv⟩ := U128.checked_div_of_ne m constants.PRECISION
    (by rw [precision_val]; norm_num)
  have hqv' : q.val = user.staked_balance.val
      * (pool.rewards_per_token_stored.val - user.rewards_per_token_paid.val) / P := by
    rw [hqv, hmv, hBc, hdv, precision_val]
  have hqle : q.val ≤ U64.max := by
    rw [hqv']; exact le_trans (Nat.le_add_left _ _) hadd
  have hqc : (UScalar.cast .U64 q).val = q.val := cast_U64_val_of_le q hqle
  obtain ⟨e, he, hev⟩ := U64.checked_add_of_le user.rewards_earned (UScalar.cast .U64 q)
    (by rw [hqc, hqv']; exact hadd)
  refine ⟨e, ?_, by rw [hev, hqc, hqv']⟩
  unfold helpers.math.update_rewards
  simp only [lift, bind_ok, hd, hm, hq, he, hclk, stk_try_from_eq_of_le q hqle,
    core.option.Option.ok_or_some, res_branch_ok, core.result.Result.map_err_ok]

end FffProofs.Staking

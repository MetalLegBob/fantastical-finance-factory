/- Target 64 support (batch epoch2): which live Staking instructions move
   `StakePool.last_update_epoch`. Only `update_cumulative` does; claim, stake, unstake,
   deposit_rewards and anything outside the program leave it alone. -/
import FffProofs.Trace
open Aeneas Aeneas.Std Result fff_staking
namespace FffProofs.Staking

/-- **Live `unstake`** leaves `last_update_epoch` unchanged (the pool it writes is the old pool
    with only pending_rewards and total_staked replaced). -/
theorem unstake_keeps_last (ctx ctx' : UnstakeCtx) (amount : U64)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (h : instructions.unstake.handler ctx amount = ok (.Ok (), ctx')) :
    ctx'.accounts.stake_pool.data.last_update_epoch
      = ctx.accounts.stake_pool.data.last_update_epoch := by
  unfold instructions.unstake.handler at h
  cases rc with
  | Err e =>
    simp [hclk, from_residual_same,
      anchor_lang.error.Error.Insts.CoreConvertFromStakingError.from] at h
  | Ok c =>
    simp [hclk, lift, anchor_lang.SignerData.key, anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
      anchor_lang.error.Error.Insts.CoreConvertFromStakingError.from] at h
    obtain ⟨⟨res, u⟩, hu⟩ := update_rewards_total ctx.accounts.stake_pool.data
      ctx.accounts.user_stake.data _ hclk
    rw [hu] at h
    by_cases h0 : 0 < amount.val
    swap; · rw [if_neg h0] at h; simp at h
    rw [if_pos h0] at h
    by_cases hown : ctx.accounts.user_stake.data.owner = ctx.accounts.user.info.key
    swap; · rw [if_neg hown] at h; simp at h
    rw [if_pos hown] at h
    by_cases hbal : amount.val ≤ ctx.accounts.user_stake.data.staked_balance.val
    swap; · rw [if_neg hbal] at h; simp at h
    rw [if_pos hbal] at h
    by_cases hts : 0 < ctx.accounts.user_stake.data.last_claim_ts.val
    case' pos =>
      rw [if_pos hts] at h
      by_cases hcool : constants.COOLDOWN_SECONDS.val ≤ (core.option.Option.unwrap_or
          (c.unix_timestamp.checked_sub ctx.accounts.user_stake.data.last_claim_ts) 0#i64).val
      swap; · rw [if_neg hcool] at h; simp at h
      rw [if_pos hcool] at h
    case' neg => rw [if_neg hts] at h
    all_goals (
      obtain ⟨a1, -, h⟩ := (bind_eq_ok_iff _ _ _).1 h
      cases res with
      | Err e => simp [from_residual_same] at h
      | Ok _ =>
        simp at h
        by_cases hre : 0 < u.rewards_earned.val
        case' pos =>
          rw [if_pos hre] at h
          rcases hp : U64.checked_add ctx.accounts.stake_pool.data.pending_rewards u.rewards_earned
            with _ | val1 <;> simp [hp, from_residual_staking] at h
        case' neg => rw [if_neg hre] at h
        all_goals (
          rcases hs1 : U64.checked_sub u.staked_balance a1 with _ | val2
            <;> simp [hs1, from_residual_staking] at h
          rcases hs2 : U64.checked_sub ctx.accounts.stake_pool.data.total_staked a1 with _ | val3
            <;> simp [hs2, from_residual_staking] at h
          by_cases hz : val2 = 0#u64
          case' pos => rw [if_pos hz] at h
          case' neg => rw [if_neg hz] at h
          all_goals (
            obtain ⟨pu, hpu, h⟩ := (bind_eq_ok_iff _ _ _).1 h
            simp only [ok.injEq] at hpu
            subst hpu
            try dsimp only at h
            obtain ⟨aid, -, h⟩ := (bind_eq_ok_iff _ _ _).1 h
            obtain ⟨aid1, -, h⟩ := (bind_eq_ok_iff _ _ _).1 h
            obtain ⟨aid2, -, h⟩ := (bind_eq_ok_iff _ _ _).1 h
            obtain ⟨aid3, -, h⟩ := (bind_eq_ok_iff _ _ _).1 h
            obtain ⟨aid4, -, h⟩ := (bind_eq_ok_iff _ _ _).1 h
            obtain ⟨r5, -, h⟩ := (bind_eq_ok_iff _ _ _).1 h
            cases r5 with
            | Err e => simp [from_residual_same] at h
            | Ok x =>
              cases x
              simp at h
              subst h
              rfl)))

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Every live Staking step** either leaves `last_update_epoch` alone or is a successful
    `update_cumulative(epoch)` call, which sets it to `epoch` (and needed it below `epoch`). -/
theorem sstep_last (m : Nat) (w w' : SWorld ι) (hs : SStep m w w') :
    w'.pool.last_update_epoch = w.pool.last_update_epoch ∨
    ∃ (ctx ctx' : Ctx) (epoch : U32),
      ctx.accounts.stake_pool.data = w.pool ∧
      instructions.update_cumulative.handler ctx epoch = ok (.Ok (), ctx') ∧
      w'.pool = ctx'.accounts.stake_pool.data ∧
      w.pool.last_update_epoch.val < epoch.val ∧ w'.pool.last_update_epoch = epoch := by
  cases hs with
  | claim ctx ctx' j rc rent mu hclk hrent hmin hm hpool hj he h =>
    left
    obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, -, -, -, hp, -⟩ :=
      claim_ok_inv ctx ctx' rc hclk rent hrent mu hmin h
    simp only; rw [hp, ← hpool]
  | stake ctx ctx' amount j rc hclk hpool hj h =>
    left
    obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hp, -⟩ :=
      stake_ok_inv ctx ctx' amount rc hclk h
    simp only; rw [hp, ← hpool]
  | unstake ctx ctx' amount j rc hclk hpool hj h =>
    left; simp only; rw [unstake_keeps_last ctx ctx' amount rc hclk h, hpool]
  | updateCumulative ctx ctx' epoch rc hclk hpool h =>
    right
    obtain ⟨hlt, -, hl, -⟩ := handler_ok_inv ctx ctx' epoch rc hclk h
    exact ⟨ctx, ctx', epoch, hpool, h, rfl, hpool ▸ hlt, hl⟩
  | deposit ctx ctx' amount rc hclk hpool h =>
    left
    obtain ⟨_, -, -, -, hp, -⟩ := deposit_ok_inv ctx ctx' amount rc hclk h
    simp only; rw [hp, ← hpool]
  | outside e' he => left; rfl

end

end FffProofs.Staking

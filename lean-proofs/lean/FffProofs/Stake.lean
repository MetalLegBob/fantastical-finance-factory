/- Target 7 (bookkeeping half) and target 5 support on the LIVE `stake` instruction
   (programs/staking/src/instructions/stake.rs, 09fa2c6fc, byte-identical, pinned).
   Machine-translated by Aeneas. Stand-in gaps used: Clock (S2), Account deref (S3, S4), Signer
   key and account info (S9, S18), Pubkey equality and default (S8, S17), the account-info
   conversions (S20, S21) and the opaque token CPI helper (S22). Anchor's `init_if_needed` and
   account constraints run before the handler and are not modelled; on `Err` Solana discards
   every write. -/
import FffProofs.Unstake
open Aeneas Aeneas.Std Result fff_staking
namespace FffProofs.Staking

abbrev StakeCtx := anchor_lang.Context instructions.stake.Stake instructions.stake.StakeBumps

/-- When the live `update_rewards` succeeds, the position's checkpoint is moved up to the pool's
    accumulator. -/
theorem update_rewards_ok_checkpoint (pool : state.stake_pool.StakePool)
    (user u : state.user_stake.UserStake)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (h : helpers.math.update_rewards pool user = ok (.Ok (), u)) :
    u.rewards_per_token_paid = pool.rewards_per_token_stored := by
  unfold helpers.math.update_rewards at h
  rcases h1 : U128.checked_sub pool.rewards_per_token_stored user.rewards_per_token_paid with _ | d
    <;> simp [h1, lift, from_residual_staking] at h
  rcases h2 : U128.checked_mul (UScalar.cast .U128 user.staked_balance) d with _ | m
    <;> simp [h2, from_residual_staking] at h
  rcases h3 : U128.checked_div m constants.PRECISION with _ | q
    <;> simp [h3, from_residual_staking] at h
  by_cases hq : q.val ≤ U64.max
  · simp [stk_try_from_eq_of_le q hq, core.result.Result.map_err] at h
    rcases h4 : U64.checked_add user.rewards_earned (UScalar.cast .U64 q) with _ | e
      <;> simp [h4, from_residual_staking] at h
    cases rc <;> simp [hclk, from_residual_same] at h
    obtain rfl := h; rfl
  · simp [stk_try_from_eq_of_gt q hq, core.result.Result.map_err,
      helpers.math.update_rewards.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once,
      from_residual_same, anchor_lang.error.Error.Insts.CoreConvertFromStakingError.from] at h

set_option linter.unusedTactic false in
/-- Inversion: every way the live `stake` handler can return `Ok`. `v` is the position after the
    new-user initialisation (if the owner field was the all-zero key) and before `update_rewards`:
    either the stored position unchanged, or (new user) the same earned with the checkpoint set to
    the accumulator. -/
theorem stake_ok_inv (ctx ctx' : StakeCtx) (amount : U64)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (h : instructions.stake.handler ctx amount = ok (.Ok (), ctx')) :
    ∃ c v u aid aid1 aid2 aid3 b t,
      rc = .Ok c ∧ 0 < amount.val ∧
      v.staked_balance = ctx.accounts.user_stake.data.staked_balance ∧
      helpers.math.update_rewards ctx.accounts.stake_pool.data v = ok (.Ok (), u) ∧
      helpers.transfer.transfer_checked_with_hook aid aid1 aid2 aid3 ctx.accounts.user.info
        ctx.remaining_accounts amount constants.PROFIT_DECIMALS
        (Std.Array.empty (Slice (Slice U8))).to_slice = ok (.Ok ()) ∧
      -- the CPI's accounts: token program, source = the user's token account, mint,
      -- destination = the stake vault (authority = the signing user, no PDA seeds, above)
      aid = ctx.accounts.token_program.info ∧
      aid1 = ctx.accounts.user_token_account.info ∧
      aid2 = ctx.accounts.profit_mint.info ∧
      aid3 = ctx.accounts.stake_vault.info ∧
      ctx'.accounts.stake_pool.data = { ctx.accounts.stake_pool.data with total_staked := t } ∧
      t.val = ctx.accounts.stake_pool.data.total_staked.val + amount.val ∧
      ctx'.accounts.user_stake.data = { u with staked_balance := b } ∧
      b.val = ctx.accounts.user_stake.data.staked_balance.val + amount.val ∧
      ctx'.remaining_accounts = ctx.remaining_accounts ∧
      ctx'.accounts.user = ctx.accounts.user ∧
      (v = ctx.accounts.user_stake.data ∨
        (v.rewards_earned = ctx.accounts.user_stake.data.rewards_earned ∧
         v.rewards_per_token_paid = ctx.accounts.stake_pool.data.rewards_per_token_stored)) := by
  unfold instructions.stake.handler at h
  by_cases h0 : 0 < amount.val
  swap; · simp [h0, anchor_lang.error.Error.Insts.CoreConvertFromStakingError.from] at h
  cases rc with
  | Err e => simp [h0, hclk, from_residual_same] at h
  | Ok c =>
    simp [h0, hclk, lift, anchor_lang.SignerData.key, anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
      anchor_lang.SignerData.to_account_info] at h
    obtain ⟨p0, -, h⟩ := (bind_eq_ok_iff _ _ _).1 h
    obtain ⟨v, hv, h⟩ := (bind_eq_ok_iff _ _ _).1 h
    have hvb : v.data.staked_balance = ctx.accounts.user_stake.data.staked_balance := by
      split_ifs at hv <;> (simp at hv; subst hv; rfl)
    have hvs : v.data = ctx.accounts.user_stake.data ∨
        (v.data.rewards_earned = ctx.accounts.user_stake.data.rewards_earned ∧
         v.data.rewards_per_token_paid = ctx.accounts.stake_pool.data.rewards_per_token_stored) := by
      split_ifs at hv
      · simp at hv; subst hv; exact Or.inr ⟨rfl, rfl⟩
      · simp at hv; subst hv; exact Or.inl rfl
    obtain ⟨⟨res, u⟩, hu⟩ := update_rewards_total ctx.accounts.stake_pool.data v.data _ hclk
    rw [hu] at h
    have hkb := (update_rewards_keeps _ _ _ _ _ hclk hu).1
    cases res with
    | Err e => simp [from_residual_same] at h
    | Ok _ =>
      simp at h
      rcases hs1 : U64.checked_add u.staked_balance amount with _ | val1
        <;> simp [hs1, from_residual_staking] at h
      rcases hs2 : U64.checked_add ctx.accounts.stake_pool.data.total_staked amount with _ | val2
        <;> simp [hs2, from_residual_staking] at h
      have sv1 := U64.checked_add_some _ _ _ hs1
      have sv2 := U64.checked_add_some _ _ _ hs2
      obtain ⟨aid, haid, h⟩ := (bind_eq_ok_iff _ _ _).1 h
      obtain ⟨aid1, haid1, h⟩ := (bind_eq_ok_iff _ _ _).1 h
      obtain ⟨aid2, haid2, h⟩ := (bind_eq_ok_iff _ _ _).1 h
      obtain ⟨aid3, haid3, h⟩ := (bind_eq_ok_iff _ _ _).1 h
      obtain ⟨r4, hr4, h⟩ := (bind_eq_ok_iff _ _ _).1 h
      cases r4 with
      | Err e => simp [from_residual_same] at h
      | Ok x =>
        cases x
        simp at h
        subst h
        simp only [anchor_lang.Interface.to_account_info,
          anchor_lang.InterfaceAccount.to_account_info, ok.injEq] at haid haid1 haid2 haid3
        refine ⟨c, v.data, u, aid, aid1, aid2, aid3, val1, val2, rfl, h0, hvb, hu, hr4, haid.symm,
          haid1.symm, haid2.symm, haid3.symm, rfl, sv2,
          rfl, by rw [sv1, hkb, hvb], rfl, rfl, hvs⟩

/-- Target 7, bookkeeping half, on the live `stake`: total_staked and the position's balance
    both rise by exactly `amount`, and the token CPI was called (and returned Ok) to move exactly
    `amount` with the signing user as authority. So total_staked = D + this balance + the rest is
    preserved, for any D and rest. Rewards state is untouched: pending_rewards and the
    accumulator are unchanged. (Token balances: the CPI helper is opaque; see gap report.) -/
theorem stake_keeps_total_staked_books (ctx ctx' : StakeCtx) (amount : U64)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (h : instructions.stake.handler ctx amount = ok (.Ok (), ctx'))
    (D rest : Nat)
    (hI : ctx.accounts.stake_pool.data.total_staked.val
      = D + ctx.accounts.user_stake.data.staked_balance.val + rest) :
    ctx'.accounts.stake_pool.data.total_staked.val
      = D + ctx'.accounts.user_stake.data.staked_balance.val + rest ∧
    (∃ aid aid1 aid2 aid3,
      helpers.transfer.transfer_checked_with_hook aid aid1 aid2 aid3 ctx.accounts.user.info
        ctx.remaining_accounts amount constants.PROFIT_DECIMALS
        (Std.Array.empty (Slice (Slice U8))).to_slice = ok (.Ok ())) ∧
    ctx'.accounts.user_stake.data.staked_balance.val
      = ctx.accounts.user_stake.data.staked_balance.val + amount.val ∧
    ctx'.accounts.stake_pool.data.total_staked.val
      = ctx.accounts.stake_pool.data.total_staked.val + amount.val ∧
    ctx'.accounts.stake_pool.data.pending_rewards = ctx.accounts.stake_pool.data.pending_rewards ∧
    ctx'.accounts.stake_pool.data.rewards_per_token_stored
      = ctx.accounts.stake_pool.data.rewards_per_token_stored := by
  obtain ⟨c, v, u, aid, aid1, aid2, aid3, b, t, -, -, -, -, ht, -, -, -, -, hp, htv, hus, hbv, -⟩ :=
    stake_ok_inv ctx ctx' amount rc hclk h
  rw [hp, hus]
  simp only
  exact ⟨by omega, ⟨aid, aid1, aid2, aid3, ht⟩, hbv, htv, trivial, trivial⟩

/-- Supports target 5 ("only epochs while staked"): after a successful `stake`, the position's
    checkpoint equals the pool's accumulator, so the new balance earns nothing for epochs already
    finalised. Rewards earned before the stake are kept (brought up to date by `update_rewards`
    at the old balance). -/
theorem stake_checkpoints_position (ctx ctx' : StakeCtx) (amount : U64)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (h : instructions.stake.handler ctx amount = ok (.Ok (), ctx')) :
    ctx'.accounts.user_stake.data.rewards_per_token_paid
      = ctx'.accounts.stake_pool.data.rewards_per_token_stored := by
  obtain ⟨c, v, u, aid, aid1, aid2, aid3, b, t, -, -, -, hu, -, -, -, -, -, hp, -, hus, -⟩ :=
    stake_ok_inv ctx ctx' amount rc hclk h
  rw [hp, hus]
  exact update_rewards_ok_checkpoint ctx.accounts.stake_pool.data v u rc hclk hu

end FffProofs.Staking

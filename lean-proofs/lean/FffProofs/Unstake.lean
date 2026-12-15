/- Targets 6 and 7 (bookkeeping half) on the LIVE `unstake` instruction
   (programs/staking/src/instructions/unstake.rs, 09fa2c6fc, byte-identical, pinned).
   Machine-translated by Aeneas. Stand-in gaps used: Clock (S2), Signer key (S9), Pubkey
   equality (S8), the account-info conversions (S19-S21) and the token CPI helper
   `transfer_checked_with_hook` (S22), which is opaque: these theorems say what the handler asked
   the CPI to do and that it returned Ok, not what it did to token balances. Anchor's account
   constraints run before the handler and are not modelled; on `Err` Solana discards every
   write. -/
import FffProofs.Claim
open Aeneas Aeneas.Std Result fff_staking
namespace FffProofs.Staking

theorem bind_eq_ok_iff {α β : Type} (x : Result α) (f : α → Result β) (y : β) :
    (x >>= f) = ok y ↔ ∃ a, x = ok a ∧ f a = ok y := by
  constructor
  · intro h
    cases x with
    | ret a => exact ⟨a, rfl, by simpa using h⟩
    | vis i k => simp at h
    | div => simp at h
  · rintro ⟨a, rfl, h⟩; simpa using h


abbrev UnstakeCtx := anchor_lang.Context instructions.unstake.Unstake
  instructions.unstake.UnstakeBumps

theorem u64_sat_sub_val (x y : U64) :
    (core.num.U64.saturating_sub x y).val = x.val - y.val := by
  have hx : x.val < 2 ^ 64 := by have := x.hmax; simpa using this
  rw [show (core.num.U64.saturating_sub x y).val
      = (BitVec.ofNat 64 (max 0 (x.val - y.val))).toNat from rfl, BitVec.toNat_ofNat]
  simp only [Nat.zero_max]
  exact Nat.mod_eq_of_lt (by omega)

/-- `update_rewards` never changes a position's staked balance or owner. -/
theorem update_rewards_keeps (pool : state.stake_pool.StakePool)
    (user u : state.user_stake.UserStake) (r : core.result.Result Unit anchor_lang.error.Error)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (h : helpers.math.update_rewards pool user = ok (r, u)) :
    u.staked_balance = user.staked_balance ∧ u.owner = user.owner := by
  unfold helpers.math.update_rewards at h
  rcases h1 : U128.checked_sub pool.rewards_per_token_stored user.rewards_per_token_paid with _ | d
    <;> simp [h1, lift, from_residual_staking] at h
  · obtain ⟨-, rfl⟩ := h; simp
  rcases h2 : U128.checked_mul (UScalar.cast .U128 user.staked_balance) d with _ | m
    <;> simp [h2, from_residual_staking] at h
  · obtain ⟨-, rfl⟩ := h; simp
  rcases h3 : U128.checked_div m constants.PRECISION with _ | q
    <;> simp [h3, from_residual_staking] at h
  · obtain ⟨-, rfl⟩ := h; simp
  by_cases hq : q.val ≤ U64.max
  · simp [stk_try_from_eq_of_le q hq, core.result.Result.map_err] at h
    rcases h4 : U64.checked_add user.rewards_earned (UScalar.cast .U64 q) with _ | e
      <;> simp [h4, from_residual_staking] at h
    · obtain ⟨-, rfl⟩ := h; simp
    cases rc <;> simp [hclk, from_residual_same] at h <;> (obtain ⟨-, rfl⟩ := h; simp)
  · simp [stk_try_from_eq_of_gt q hq, core.result.Result.map_err,
      helpers.math.update_rewards.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once,
      from_residual_same, anchor_lang.error.Error.Insts.CoreConvertFromStakingError.from] at h
    obtain ⟨-, rfl⟩ := h; simp

set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
/-- Inversion: every way the live `unstake` handler can return `Ok`. -/
theorem unstake_ok_inv (ctx ctx' : UnstakeCtx) (amount : U64)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (h : instructions.unstake.handler ctx amount = ok (.Ok (), ctx')) :
    ∃ c u a1 aid aid1 aid2 aid3 aid4 seeds,
      rc = .Ok c ∧
      helpers.math.update_rewards ctx.accounts.stake_pool.data ctx.accounts.user_stake.data
        = ok (.Ok (), u) ∧
      0 < amount.val ∧
      ctx.accounts.user_stake.data.owner = ctx.accounts.user.info.key ∧
      amount.val ≤ ctx.accounts.user_stake.data.staked_balance.val ∧
      (0 < ctx.accounts.user_stake.data.last_claim_ts.val →
        constants.COOLDOWN_SECONDS.val ≤ (core.option.Option.unwrap_or
          (c.unix_timestamp.checked_sub ctx.accounts.user_stake.data.last_claim_ts) 0#i64).val) ∧
      (a1 = amount ∨ (a1 = ctx.accounts.user_stake.data.staked_balance ∧
        ctx.accounts.user_stake.data.staked_balance.val - amount.val
          < constants.MINIMUM_STAKE.val)) ∧
      helpers.transfer.transfer_checked_with_hook aid aid1 aid2 aid3 aid4 ctx.remaining_accounts a1
        constants.PROFIT_DECIMALS seeds = ok (.Ok ()) ∧
      -- the CPI's accounts and signer: token program, source = stake vault, mint,
      -- destination = the user's token account, authority = the stake pool PDA,
      -- signed with the pool's seeds and bump
      aid = ctx.accounts.token_program.info ∧
      aid1 = ctx.accounts.stake_vault.info ∧
      aid2 = ctx.accounts.profit_mint.info ∧
      aid3 = ctx.accounts.user_token_account.info ∧
      aid4 = ctx.accounts.stake_pool.info ∧
      seeds = (Array.make 1#usize [(Array.make 2#usize [constants.STAKE_POOL_SEED,
        (Array.make 1#usize [ctx.accounts.stake_pool.data.bump]).to_slice]).to_slice]).to_slice ∧
      ctx'.accounts.stake_pool.data.pending_rewards.val
        = ctx.accounts.stake_pool.data.pending_rewards.val + u.rewards_earned.val ∧
      ctx'.accounts.stake_pool.data.total_staked.val + a1.val
        = ctx.accounts.stake_pool.data.total_staked.val ∧
      ctx'.accounts.stake_pool.data.rewards_per_token_stored
        = ctx.accounts.stake_pool.data.rewards_per_token_stored ∧
      ctx'.accounts.user_stake.data.rewards_earned.val = 0 ∧
      ctx'.accounts.user_stake.data.staked_balance.val + a1.val
        = ctx.accounts.user_stake.data.staked_balance.val ∧
      ctx'.accounts.user_stake.data.rewards_per_token_paid = u.rewards_per_token_paid ∧
      ctx'.accounts.user_stake.data.owner = ctx.accounts.user_stake.data.owner ∧
      ctx'.remaining_accounts = ctx.remaining_accounts ∧
      ctx'.accounts.user = ctx.accounts.user ∧
      ctx'.accounts.stake_pool.data.total_distributed
        = ctx.accounts.stake_pool.data.total_distributed := by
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
    obtain ⟨hkb, hko⟩ := update_rewards_keeps _ _ _ _ _ hclk hu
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
      have hcd : 0 < ctx.accounts.user_stake.data.last_claim_ts.val →
          constants.COOLDOWN_SECONDS.val ≤ (core.option.Option.unwrap_or
            (c.unix_timestamp.checked_sub ctx.accounts.user_stake.data.last_claim_ts) 0#i64).val :=
        fun _ => hcool
    case' neg =>
      rw [if_neg hts] at h
      have hcd : 0 < ctx.accounts.user_stake.data.last_claim_ts.val →
          constants.COOLDOWN_SECONDS.val ≤ (core.option.Option.unwrap_or
            (c.unix_timestamp.checked_sub ctx.accounts.user_stake.data.last_claim_ts) 0#i64).val :=
        fun h' => absurd h' hts
    all_goals (
      obtain ⟨a1, ha1, h⟩ := (bind_eq_ok_iff _ _ _).1 h
      have hamt : a1 = amount ∨ (a1 = ctx.accounts.user_stake.data.staked_balance ∧
          ctx.accounts.user_stake.data.staked_balance.val - amount.val
            < constants.MINIMUM_STAKE.val) := by
        rw [u64_sat_sub_val] at ha1
        by_cases q1 : 0 < ctx.accounts.user_stake.data.staked_balance.val - amount.val
        · rw [if_pos q1] at ha1
          by_cases q2 : ctx.accounts.user_stake.data.staked_balance.val - amount.val
              < constants.MINIMUM_STAKE.val
          · rw [if_pos q2] at ha1; simp at ha1; exact Or.inr ⟨ha1.symm, q2⟩
          · rw [if_neg q2] at ha1; simp at ha1; exact Or.inl ha1.symm
        · rw [if_neg q1] at ha1; simp at ha1; exact Or.inl ha1.symm
      have ha1le : a1.val ≤ ctx.accounts.user_stake.data.staked_balance.val := by
        rcases hamt with rfl | ⟨rfl, -⟩
        · exact hbal
        · exact le_refl _
      cases res with
      | Err e => simp [from_residual_same] at h
      | Ok _ =>
        simp at h
        by_cases hre : 0 < u.rewards_earned.val
        case' pos =>
          rw [if_pos hre] at h
          rcases hp : U64.checked_add ctx.accounts.stake_pool.data.pending_rewards u.rewards_earned
            with _ | val1 <;> simp [hp, from_residual_staking] at h
          have hpv := U64.checked_add_some _ _ _ hp
        case' neg => rw [if_neg hre] at h
        all_goals (
          rcases hs1 : U64.checked_sub u.staked_balance a1 with _ | val2
            <;> simp [hs1, from_residual_staking] at h
          rcases hs2 : U64.checked_sub ctx.accounts.stake_pool.data.total_staked a1 with _ | val3
            <;> simp [hs2, from_residual_staking] at h
          have sv2 := U64.checked_sub_bv_spec u.staked_balance a1
          rw [hs1] at sv2
          have sv3 := U64.checked_sub_bv_spec ctx.accounts.stake_pool.data.total_staked a1
          rw [hs2] at sv3
          obtain ⟨sl2, sv2, -⟩ := sv2
          obtain ⟨sl3, sv3, -⟩ := sv3
          rw [hkb] at sv2 sl2
          by_cases hz : val2 = 0#u64
          case' pos => rw [if_pos hz] at h
          case' neg => rw [if_neg hz] at h
          all_goals (
            obtain ⟨pu, hpu, h⟩ := (bind_eq_ok_iff _ _ _).1 h
            simp only [ok.injEq] at hpu
            subst hpu
            try dsimp only at h
            obtain ⟨aid, haid, h⟩ := (bind_eq_ok_iff _ _ _).1 h
            obtain ⟨aid1, haid1, h⟩ := (bind_eq_ok_iff _ _ _).1 h
            obtain ⟨aid2, haid2, h⟩ := (bind_eq_ok_iff _ _ _).1 h
            obtain ⟨aid3, haid3, h⟩ := (bind_eq_ok_iff _ _ _).1 h
            obtain ⟨aid4, haid4, h⟩ := (bind_eq_ok_iff _ _ _).1 h
            obtain ⟨r5, hr5, h⟩ := (bind_eq_ok_iff _ _ _).1 h
            cases r5 with
            | Err e => simp [from_residual_same] at h
            | Ok x =>
              cases x
              simp at h
              subst h
              simp only [anchor_lang.Interface.to_account_info,
                anchor_lang.InterfaceAccount.to_account_info, anchor_lang.Account.to_account_info,
                ok.injEq] at haid haid1 haid2 haid3 haid4
              refine ⟨c, u, a1, aid, aid1, aid2, aid3, aid4, _, rfl, hu, h0, hown, hbal, hcd, hamt,
                hr5, haid.symm, haid1.symm, haid2.symm, haid3.symm, haid4.symm, rfl, ?_⟩
              simp only
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              all_goals first
                | trivial | rfl | omega | exact hko | (simp; done) | (simp; omega)
                | (simp only [UScalar.val, Nat.not_lt, Nat.le_zero] at hre ⊢; omega))))

/-- Target 6 on the live `unstake`: a successful unstake hands the position's up-to-date
    rewards_earned (as computed by the live `update_rewards`) back to `pending_rewards` exactly,
    and leaves the position at 0, so pending + earned is unchanged. The instruction moves no
    lamports: it has no escrow account and the user's account (lamports included) is untouched. -/
theorem unstake_forfeits_exactly (ctx ctx' : UnstakeCtx) (amount : U64)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (h : instructions.unstake.handler ctx amount = ok (.Ok (), ctx')) :
    ∃ u : state.user_stake.UserStake,
      helpers.math.update_rewards ctx.accounts.stake_pool.data ctx.accounts.user_stake.data
        = ok (.Ok (), u) ∧
      ctx'.accounts.stake_pool.data.pending_rewards.val
        = ctx.accounts.stake_pool.data.pending_rewards.val + u.rewards_earned.val ∧
      ctx'.accounts.user_stake.data.rewards_earned.val = 0 ∧
      ctx'.accounts.stake_pool.data.pending_rewards.val
          + ctx'.accounts.user_stake.data.rewards_earned.val
        = ctx.accounts.stake_pool.data.pending_rewards.val + u.rewards_earned.val ∧
      ctx'.accounts.user = ctx.accounts.user := by
  obtain ⟨c, u, a1, -, -, -, -, -, -, -, hu, -, -, -, -, -, -, -, -, -, -, -, -, hp, -, -, he, -, -,
    -, -, hus, -⟩ :=
    unstake_ok_inv ctx ctx' amount rc hclk h
  exact ⟨u, hu, hp, he, by omega, hus⟩

/-- Target 7, bookkeeping half, on the live `unstake`: total_staked and the position's balance
    fall by the same amount `a1`, and the token CPI was called (and returned Ok) to send exactly
    `a1` from the vault. So if total_staked = D + this balance + the rest before, the same holds
    after, for any D and rest. (What the CPI does to token balances is not modelled: the helper
    is opaque. See gap report.) -/
theorem unstake_keeps_total_staked_books (ctx ctx' : UnstakeCtx) (amount : U64)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (h : instructions.unstake.handler ctx amount = ok (.Ok (), ctx'))
    (D rest : Nat)
    (hI : ctx.accounts.stake_pool.data.total_staked.val
      = D + ctx.accounts.user_stake.data.staked_balance.val + rest) :
    ctx'.accounts.stake_pool.data.total_staked.val
      = D + ctx'.accounts.user_stake.data.staked_balance.val + rest ∧
    ∃ a1 aid aid1 aid2 aid3 aid4 seeds,
      helpers.transfer.transfer_checked_with_hook aid aid1 aid2 aid3 aid4 ctx.remaining_accounts a1
        constants.PROFIT_DECIMALS seeds = ok (.Ok ()) ∧
      ctx.accounts.user_stake.data.staked_balance.val
        = ctx'.accounts.user_stake.data.staked_balance.val + a1.val ∧
      ctx.accounts.stake_pool.data.total_staked.val
        = ctx'.accounts.stake_pool.data.total_staked.val + a1.val := by
  obtain ⟨c, u, a1, aid, aid1, aid2, aid3, aid4, seeds, -, -, -, -, -, -, -, ht, -, -, -, -, -, -,
    -, hts, -, -, hbs, -⟩ := unstake_ok_inv ctx ctx' amount rc hclk h
  exact ⟨by omega, a1, aid, aid1, aid2, aid3, aid4, seeds, ht, by omega, by omega⟩

end FffProofs.Staking

namespace FffProofs.Staking
/-- `unstake` leaves the accumulator and the lifetime total_distributed counter unchanged. -/
theorem unstake_keeps_acc_fields (ctx ctx' : UnstakeCtx) (amount : U64)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (h : instructions.unstake.handler ctx amount = ok (.Ok (), ctx')) :
    ctx'.accounts.stake_pool.data.rewards_per_token_stored
      = ctx.accounts.stake_pool.data.rewards_per_token_stored ∧
    ctx'.accounts.stake_pool.data.total_distributed
      = ctx.accounts.stake_pool.data.total_distributed := by
  obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hr, -, -, -, -,
    -, -, hd⟩ := unstake_ok_inv ctx ctx' amount rc hclk h
  exact ⟨hr, hd⟩
end FffProofs.Staking

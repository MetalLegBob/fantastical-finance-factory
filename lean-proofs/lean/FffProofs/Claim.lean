/- Target 4 on the LIVE `claim` instruction (programs/staking/src/instructions/claim.rs,
   09fa2c6fc, byte-identical, pinned). Machine-translated by Aeneas; the stand-in gaps it uses
   (Clock, Rent, Signer/AccountInfo lamports, Pubkey equality) are S2, S8-S16 in
   docs/gap-report.md. Anchor's account constraints (PDA seeds, owner constraint) run before the
   handler and are not modelled; on `Err` Solana discards every write.

   Not modelled: aliasing between accounts. Anchor gives `user` (a signer) and `escrow_vault` (a
   PDA, which cannot sign a transaction) as distinct accounts, and the model treats them as
   distinct. -/
import FffProofs.StakingLive
open Aeneas Aeneas.Std Result fff_staking

namespace FffProofs.Staking

/-- `update_rewards` never panics: it always returns `ok`, with `Ok` or `Err` inside. -/
theorem update_rewards_total (pool : state.stake_pool.StakePool)
    (user : state.user_stake.UserStake)
    (r : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok r) :
    ∃ x, helpers.math.update_rewards pool user = ok x := by
  unfold helpers.math.update_rewards
  rcases h1 : U128.checked_sub pool.rewards_per_token_stored user.rewards_per_token_paid with _ | d
    <;> simp [lift, from_residual_staking]
  rcases h2 : U128.checked_mul (UScalar.cast .U128 user.staked_balance) d with _ | m
    <;> simp [from_residual_staking]
  rcases h3 : U128.checked_div m constants.PRECISION with _ | q <;> simp [from_residual_staking]
  by_cases hq : q.val ≤ U64.max
  · simp [stk_try_from_eq_of_le q hq, core.result.Result.map_err]
    rcases h4 : U64.checked_add user.rewards_earned (UScalar.cast .U64 q) with _ | e
      <;> simp [from_residual_staking]
    cases r <;> simp [hclk, from_residual_same]
  · simp [stk_try_from_eq_of_gt q hq, core.result.Result.map_err]
    simp [helpers.math.update_rewards.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once,
      from_residual_same, anchor_lang.error.Error.Insts.CoreConvertFromStakingError.from]

/-- The `claim` accounts context. -/
abbrev ClaimCtx := anchor_lang.Context instructions.claim.Claim instructions.claim.ClaimBumps

set_option linter.unusedTactic false in
/-- Inversion: every way the live `claim` handler can return `Ok`. -/
theorem claim_ok_inv (ctx ctx' : ClaimCtx)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (rent : anchor_lang.solana_program.rent.Rent)
    (hrent : anchor_lang.solana_program.rent.Rent.Insts.Anchor_langSolana_programSysvarSysvar.get
      = ok (.Ok rent))
    (m : U64) (hmin : anchor_lang.solana_program.rent.Rent.minimum_balance rent 0#usize = ok m)
    (h : instructions.claim.handler ctx = ok (.Ok (), ctx')) :
    ∃ c : anchor_lang.Clock, ∃ u : state.user_stake.UserStake, ∃ tc ptc : U64,
      rc = .Ok c ∧
      helpers.math.update_rewards ctx.accounts.stake_pool.data ctx.accounts.user_stake.data
        = ok (.Ok (), u) ∧
      ctx.accounts.user_stake.data.owner = ctx.accounts.user.info.key ∧
      0 < u.rewards_earned.val ∧
      m.val + u.rewards_earned.val ≤ ctx.accounts.escrow_vault.lamports.val ∧
      ctx'.accounts.escrow_vault.lamports.val
        = ctx.accounts.escrow_vault.lamports.val - u.rewards_earned.val ∧
      ctx'.accounts.user.info.lamports.val
        = ctx.accounts.user.info.lamports.val + u.rewards_earned.val ∧
      ctx'.accounts.escrow_vault.key = ctx.accounts.escrow_vault.key ∧
      ctx'.accounts.user.info.key = ctx.accounts.user.info.key ∧
      ctx'.accounts.user_stake.data =
        { u with rewards_earned := 0#u64, last_claim_ts := c.unix_timestamp,
                 total_claimed := tc } ∧
      tc.val = u.total_claimed.val + u.rewards_earned.val ∧
      ctx'.accounts.stake_pool.data = { ctx.accounts.stake_pool.data with total_claimed := ptc } ∧
      ptc.val = ctx.accounts.stake_pool.data.total_claimed.val + u.rewards_earned.val := by
  unfold instructions.claim.handler at h
  cases rc with
  | Err e => simp [hclk, from_residual_same] at h
  | Ok c =>
    simp [hclk, lift, anchor_lang.SignerData.key, anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
      anchor_lang.AccountInfoData.impl.lamports, anchor_lang.SignerData.lamports,
      anchor_lang.AccountInfoData.try_borrow_mut_lamports, anchor_lang.SignerData.try_borrow_mut_lamports,
      anchor_lang.LamportsBorrow.Insts.CoreOpsTry_traitTry.branch,
      anchor_lang.Lamports.Insts.CoreOpsDerefDerefMutU64.deref_mut, hrent, hmin,
      anchor_lang.error.Error.Insts.CoreConvertFromStakingError.from] at h
    obtain ⟨⟨res, u⟩, hu⟩ := update_rewards_total ctx.accounts.stake_pool.data
      ctx.accounts.user_stake.data _ hclk
    simp [hu] at h
    cases res with
    | Err e => split_ifs at h <;> simp [from_residual_same] at h
    | Ok _ =>
      simp at h
      split_ifs at h with howner hpos havail
      all_goals try (simp at h; done)
      rcases h1 : U64.checked_add u.total_claimed u.rewards_earned with _ | tc
        <;> simp [h1, from_residual_staking] at h
      rcases h2 : U64.checked_add ctx.accounts.stake_pool.data.total_claimed u.rewards_earned
        with _ | ptc <;> simp [h2, from_residual_staking] at h
      rcases h3 : U64.checked_sub ctx.accounts.escrow_vault.lamports u.rewards_earned
        with _ | ev <;> simp [h3, from_residual_staking] at h
      rcases h4 : U64.checked_add ctx.accounts.user.info.lamports u.rewards_earned
        with _ | uv <;> simp [h4, from_residual_staking] at h
      subst h
      have s1 := U64.checked_sub_bv_spec ctx.accounts.escrow_vault.lamports u.rewards_earned
      rw [h3] at s1
      have s2 := U64.checked_add_some _ _ _ h4
      have s3 := U64.checked_add_some _ _ _ h1
      have s4 := U64.checked_add_some _ _ _ h2
      have hav : m.val + u.rewards_earned.val ≤ ctx.accounts.escrow_vault.lamports.val := by
        have s0 := U64.checked_sub_bv_spec ctx.accounts.escrow_vault.lamports m
        rcases h0 : U64.checked_sub ctx.accounts.escrow_vault.lamports m with _ | d
        · rw [h0] at havail; simp at havail; omega
        · rw [h0] at s0 havail; simp at havail; omega
      exact ⟨c, u, tc, ptc, rfl, hu, howner, hpos, hav, s1.2.1, s2, rfl, rfl, rfl, s3, rfl, s4⟩


/-- Target 4 (a): a successful claim moves lamports from escrow to the claimant and creates none:
    escrow + user is unchanged. -/
theorem claim_conserves_lamports (ctx ctx' : ClaimCtx)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (rent : anchor_lang.solana_program.rent.Rent)
    (hrent : anchor_lang.solana_program.rent.Rent.Insts.Anchor_langSolana_programSysvarSysvar.get
      = ok (.Ok rent))
    (m : U64) (hmin : anchor_lang.solana_program.rent.Rent.minimum_balance rent 0#usize = ok m)
    (h : instructions.claim.handler ctx = ok (.Ok (), ctx')) :
    ctx'.accounts.escrow_vault.lamports.val + ctx'.accounts.user.info.lamports.val
      = ctx.accounts.escrow_vault.lamports.val + ctx.accounts.user.info.lamports.val := by
  obtain ⟨c, u, tc, ptc, -, -, -, -, hav, he, hu, -⟩ := claim_ok_inv ctx ctx' rc hclk rent hrent m hmin h
  omega

/-- Target 4 (b): a successful claim never leaves escrow below the rent-exempt minimum the runtime
    reports (whatever that value is). -/
theorem claim_keeps_rent_minimum (ctx ctx' : ClaimCtx)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (rent : anchor_lang.solana_program.rent.Rent)
    (hrent : anchor_lang.solana_program.rent.Rent.Insts.Anchor_langSolana_programSysvarSysvar.get
      = ok (.Ok rent))
    (m : U64) (hmin : anchor_lang.solana_program.rent.Rent.minimum_balance rent 0#usize = ok m)
    (h : instructions.claim.handler ctx = ok (.Ok (), ctx')) :
    m.val ≤ ctx'.accounts.escrow_vault.lamports.val := by
  obtain ⟨c, u, tc, ptc, -, -, -, -, hav, he, -⟩ := claim_ok_inv ctx ctx' rc hclk rent hrent m hmin h
  omega

/-- Target 4 (c): a successful claim pays exactly what the position had earned, brought up to date
    by the live `update_rewards`: old rewards_earned + floor(balance × (accumulator − checkpoint) /
    10^18). It pays more than 0, and leaves rewards_earned = 0 (so the same amount cannot be
    claimed twice). -/
theorem claim_pays_exactly_earned (ctx ctx' : ClaimCtx) (c : anchor_lang.Clock)
    (hclk : anchor_lang.Clock.get = ok (.Ok c))
    (rent : anchor_lang.solana_program.rent.Rent)
    (hrent : anchor_lang.solana_program.rent.Rent.Insts.Anchor_langSolana_programSysvarSysvar.get
      = ok (.Ok rent))
    (m : U64) (hmin : anchor_lang.solana_program.rent.Rent.minimum_balance rent 0#usize = ok m)
    (h : instructions.claim.handler ctx = ok (.Ok (), ctx'))
    (hpaid : ctx.accounts.user_stake.data.rewards_per_token_paid.val
               ≤ ctx.accounts.stake_pool.data.rewards_per_token_stored.val)
    (hmul : ctx.accounts.user_stake.data.staked_balance.val
              * (ctx.accounts.stake_pool.data.rewards_per_token_stored.val
                 - ctx.accounts.user_stake.data.rewards_per_token_paid.val) ≤ U128.max)
    (hadd : ctx.accounts.user_stake.data.rewards_earned.val
              + ctx.accounts.user_stake.data.staked_balance.val
                * (ctx.accounts.stake_pool.data.rewards_per_token_stored.val
                   - ctx.accounts.user_stake.data.rewards_per_token_paid.val) / P ≤ U64.max) :
    ctx'.accounts.user.info.lamports.val - ctx.accounts.user.info.lamports.val
      = ctx.accounts.user_stake.data.rewards_earned.val
        + ctx.accounts.user_stake.data.staked_balance.val
          * (ctx.accounts.stake_pool.data.rewards_per_token_stored.val
             - ctx.accounts.user_stake.data.rewards_per_token_paid.val) / P ∧
    ctx'.accounts.user_stake.data.rewards_earned.val = 0 := by
  obtain ⟨c', u, tc, ptc, -, hu, -, -, -, -, huser, -, -, hus, -⟩ :=
    claim_ok_inv ctx ctx' (.Ok c) hclk rent hrent m hmin h
  obtain ⟨e, he, hev⟩ := update_rewards_spec _ _ c hclk hpaid hmul hadd
  rw [he] at hu
  have hu' := (Prod.mk.inj (Result.ok_injective hu)).2
  subst hu'
  refine ⟨?_, by rw [hus]; simp⟩
  simp only at huser hev ⊢
  omega

end FffProofs.Staking

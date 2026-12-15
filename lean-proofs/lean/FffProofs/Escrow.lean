/- Target 4, last part: `claim` is the only instruction that debits the escrow.

   The escrow PDA (seeds ["escrow_vault"]) is created by `initialize_stake_pool` with Anchor
   `init` and no `owner`, so it is owned by the staking program (mainnet, read-only check
   2026-12-14: owner = the staking program). The runtime lets only an account's owner debit it,
   so only staking instructions can. The live staking program has six instructions (the seventh,
   `test_deposit_and_distribute`, exists only with the `test` feature, not in the live build):
   - `claim` debits it by exactly the amount paid (`claim_ok_inv`, `claim_conserves_lamports`);
   - `deposit_rewards` and `initialize_stake_pool` take it as an account but leave it unchanged
     (below, from their inversions);
   - `stake`, `unstake` and `update_cumulative` do not take it as an account at all (their
     account structs, machine-translated in `FffStaking/Types.lean`, have no escrow field), so
     they cannot write it.
   Over any run (`SStep`), the escrow therefore falls only in claim steps (below). -/
import FffProofs.Trace
open Aeneas Aeneas.Std Result fff_staking
namespace FffProofs.Staking

/-- deposit_rewards and initialize_stake_pool leave the escrow account exactly as it was. -/
theorem escrow_untouched_by_deposit_and_init
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc) :
    (∀ (ctx ctx' : DepositCtx) (amount : U64),
      instructions.deposit_rewards.handler ctx amount = ok (.Ok (), ctx') →
      ctx'.accounts.escrow_vault = ctx.accounts.escrow_vault) ∧
    (∀ ctx ctx' : InitCtx,
      instructions.initialize_stake_pool.handler ctx = ok (.Ok (), ctx') →
      ctx'.accounts.escrow_vault = ctx.accounts.escrow_vault) := by
  refine ⟨fun ctx ctx' amount h => ?_, fun ctx ctx' h => ?_⟩
  · obtain ⟨_, -, -, -, -, he, -⟩ := deposit_ok_inv ctx ctx' amount rc hclk h; exact he
  · obtain ⟨-, -, he, -⟩ := init_ok_inv ctx ctx' rc hclk h; exact he

/-- Over any step, the escrow falls only if the step is a live claim. -/
theorem escrow_falls_only_in_claim {ι : Type} [Fintype ι] [DecidableEq ι] (m : Nat)
    (w w' : SWorld ι) (hs : SStep m w w') (hlt : w'.escrow < w.escrow) :
    ∃ (ctx ctx' : ClaimCtx), instructions.claim.handler ctx = ok (.Ok (), ctx') ∧
      ctx.accounts.escrow_vault.lamports.val = w.escrow ∧
      ctx'.accounts.escrow_vault.lamports.val = w'.escrow := by
  cases hs with
  | claim ctx ctx' j rc rent mu hclk hrent hmin hm hpool hj he h => exact ⟨ctx, ctx', h, he, rfl⟩
  | stake => exact absurd hlt (lt_irrefl _)
  | unstake => exact absurd hlt (lt_irrefl _)
  | updateCumulative => exact absurd hlt (lt_irrefl _)
  | deposit => simp only at hlt; omega
  | outside e' he => simp only at hlt; omega

end FffProofs.Staking

/- Target 80: why INIT-ZERO is needed. The live `initialize_pool` never writes `locked`; it keeps
   whatever the account held (`init_keeps_lock`). On-chain Anchor's `init` hands it a freshly
   created zero-filled account, so `locked` starts false. Without that fact the statement is
   false: given a (hypothetical) account with `locked = true`, the live handler succeeds and the
   pool stays locked. -/
import FffProofs.Amm2Witness
open Aeneas Aeneas.Std Result fff_amm

namespace FffProofs.Amm.Witness2
open FffProofs.Amm FffProofs.Amm.Witness

def initCtxLocked : InitCtx :=
  { initCtx with accounts := { initCtx.accounts with
      pool := ⟨{ pool0 with locked := true }, ai KP, ()⟩ } }

/-- **Target 80, counterexample without INIT-ZERO.** -/
theorem init_keeps_stale_lock
    (hcmp : anchor_lang.Pubkey.Insts.CoreCmpPartialOrdPubkey.partial_cmp CRIME KQ = ok (some .lt))
    (hval : ∀ i, helpers.mint_policy.validate_amount_preserving_mint i = ok (.Ok ()))
    (hspl : ∀ a b c d e f g s, helpers.transfers.transfer_spl a b c d e f g s = ok (.Ok ())) :
    ∃ c1, instructions.initialize_pool.handler initCtxLocked 100#u16 1000000#u64 1000000#u64 =
      ok (.Ok (), c1) ∧ c1.accounts.pool.data.locked = true := by
  have : ∃ c1, instructions.initialize_pool.handler initCtxLocked 100#u16 1000000#u64 1000000#u64 =
      ok (.Ok (), c1) := by
    unfold instructions.initialize_pool.handler
    simp [initCtxLocked, initCtx, mintA, mintB, tpSpl, ai, hcmp, hval, hspl, amm_unfold,
      instructions.initialize_pool.infer_pool_type, spl_id_eq, crime_ne_kq, spl_ne_t22,
      max_lp_fee_val]
  obtain ⟨c1, h1⟩ := this
  exact ⟨c1, h1, by rw [init_keeps_lock _ _ _ _ _ h1]; rfl⟩

end FffProofs.Amm.Witness2

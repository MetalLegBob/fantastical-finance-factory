/- Target 91 on the live transfer-hook admin handlers: the whitelist only grows, and a burned
   whitelist authority can never come back.

   Assumption INIT (Anchor `init`): `initialize_authority` and `add_whitelist_entry` create their
   account with Anchor `init`, which fails if the account already exists. So
   `initialize_authority` succeeds at most once (on mainnet it already has: the WhitelistAuthority
   account `J3cjg1HF…` exists with `initialized = true`, read 2026-12-14), and an entry, once
   created, is never rewritten. The program has no instruction that closes or edits an entry
   (the live `#[program]` has six: initialize_authority, add_whitelist_entry, transfer_authority,
   burn_authority, initialize_extra_account_meta_list, transfer_hook), and no other program can
   write an account the hook program owns. -/
import FffProofs.HookTransfer
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Insert
open Aeneas Aeneas.Std Result fff_hook
namespace FffProofs.Hook
set_option linter.unusedSimpArgs false

abbrev AddCtx := anchor_lang.Context instructions.add_whitelist_entry.AddWhitelistEntry
  instructions.add_whitelist_entry.AddWhitelistEntryBumps
abbrev BurnCtx := anchor_lang.Context instructions.burn_authority.BurnAuthority
  instructions.burn_authority.BurnAuthorityBumps
abbrev XferCtx := anchor_lang.Context instructions.transfer_authority.TransferAuthority
  instructions.transfer_authority.TransferAuthorityBumps
abbrev InitCtx := anchor_lang.Context instructions.initialize_authority.InitializeAuthority
  instructions.initialize_authority.InitializeAuthorityBumps

def ZERO : Pubkey := Array.make 32#usize (List.replicate 32 0#u8) (by simp)

/-- `add_whitelist_entry` succeeds only for the current authority, never for the zero key or
    the System program, writes the new entry's address, and leaves the authority as it was. -/
theorem add_ok_inv (ctx ctx' : AddCtx) (h : instructions.add_whitelist_entry.handler ctx = ok (.Ok (), ctx')) :
    ctx.accounts.whitelist_authority.data.authority = some ctx.accounts.authority.info.key ∧
    ctx.accounts.address_to_whitelist.info.key ≠ ZERO ∧
    ctx'.accounts.whitelist_entry.data.address = ctx.accounts.address_to_whitelist.info.key ∧
    ctx'.accounts.whitelist_authority.data = ctx.accounts.whitelist_authority.data := by
  unfold instructions.add_whitelist_entry.handler at h
  simp only [anchor_lang.UncheckedAccount.key, anchor_lang.accounts_regionfree.Account.Insts.CoreOpsDerefDeref.deref,
    anchor_lang.SignerData.key, bind_tc_ok] at h
  by_cases ha : ctx.accounts.whitelist_authority.data.authority = some ctx.accounts.authority.info.key
  swap
  · rcases hw : ctx.accounts.whitelist_authority.data.authority with _ | w <;>
      simp_all [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
        anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
        anchor_lang.error.Error.Insts.CoreConvertFromTransferHookError.from]
  refine ⟨ha, ?_⟩
  simp [ha, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq, anchor_lang.Pubkey.Insts.CoreDefaultDefault.default,
    core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, anchor_lang.system_program.ID,
    anchor_lang.accounts_regionfree.Account.Insts.CoreOpsDerefDerefMut.deref_mut,
    anchor_lang.error.Error.Insts.CoreConvertFromTransferHookError.from] at h
  by_cases hz : ctx.accounts.address_to_whitelist.info.key = ZERO
  · simp [ZERO] at hz; simp [hz] at h
  refine ⟨hz, ?_⟩
  have hz' := hz
  simp [ZERO] at hz'
  simp [hz'] at h
  obtain ⟨r, hr, h⟩ := (bind_eq_ok_iff _ _ _).1 h
  rcases r with c | e
  · simp [core.result.Result.Insts.CoreOpsTry.branch] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h

/-- Once the authority is burned (`none`), `add_whitelist_entry` can never succeed. -/
theorem add_fails_after_burn (ctx ctx' : AddCtx)
    (hb : ctx.accounts.whitelist_authority.data.authority = none) :
    instructions.add_whitelist_entry.handler ctx ≠ ok (.Ok (), ctx') := by
  intro h; have := (add_ok_inv ctx ctx' h).1; rw [hb] at this; cases this

/-- `burn_authority` leaves the authority `none`, keeps `initialized`, and succeeds only if the
    authority was already `none` (idempotent) or is the signer. -/
theorem burn_ok_inv (ctx ctx' : BurnCtx) (h : instructions.burn_authority.handler ctx = ok (.Ok (), ctx')) :
    ctx'.accounts.whitelist_authority.data =
      { ctx.accounts.whitelist_authority.data with authority := none } ∧
    (ctx.accounts.whitelist_authority.data.authority = none ∨
     ctx.accounts.whitelist_authority.data.authority = some ctx.accounts.authority.info.key) := by
  unfold instructions.burn_authority.handler at h
  rcases hw : ctx.accounts.whitelist_authority.data.authority with _ | w
  · simp [hw, anchor_lang.accounts_regionfree.Account.Insts.CoreOpsDerefDeref.deref] at h
    obtain ⟨-, rfl⟩ := h
    rcases hd : ctx.accounts.whitelist_authority.data with ⟨a, i⟩
    simp_all
  · simp [hw, anchor_lang.accounts_regionfree.Account.Insts.CoreOpsDerefDeref.deref,
      anchor_lang.SignerData.key, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
      anchor_lang.accounts_regionfree.Account.Insts.CoreOpsDerefDerefMut.deref_mut,
      anchor_lang.error.Error.Insts.CoreConvertFromTransferHookError.from] at h
    by_cases hs : w = ctx.accounts.authority.info.key
    · simp [hs] at h; obtain ⟨-, rfl⟩ := h; simp [hs]
    · simp [hs] at h

/-- `transfer_authority` succeeds only for the current authority, never to the zero key, and
    sets the authority to `some new_authority` (nothing else changes). -/
theorem xfer_ok_inv (ctx ctx' : XferCtx) (n : Pubkey)
    (h : instructions.transfer_authority.handler ctx n = ok (.Ok (), ctx')) :
    ctx.accounts.whitelist_authority.data.authority = some ctx.accounts.authority.info.key ∧
    n ≠ ZERO ∧
    ctx'.accounts.whitelist_authority.data =
      { ctx.accounts.whitelist_authority.data with authority := some n } := by
  unfold instructions.transfer_authority.handler at h
  by_cases hz : n = ZERO
  · simp [hz, ZERO, anchor_lang.Pubkey.Insts.CoreDefaultDefault.default, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
      anchor_lang.error.Error.Insts.CoreConvertFromTransferHookError.from] at h
  have hz' := hz
  simp [ZERO] at hz'
  simp [hz', anchor_lang.Pubkey.Insts.CoreDefaultDefault.default, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
    anchor_lang.accounts_regionfree.Account.Insts.CoreOpsDerefDeref.deref,
    anchor_lang.SignerData.key, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    anchor_lang.accounts_regionfree.Account.Insts.CoreOpsDerefDerefMut.deref_mut,
    anchor_lang.error.Error.Insts.CoreConvertFromTransferHookError.from] at h
  rcases hw : ctx.accounts.whitelist_authority.data.authority with _ | w
  · simp [hw] at h
  · by_cases hs : w = ctx.accounts.authority.info.key
    · simp [hw, hs, core.option.Option.unwrap] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨by rw [hs], hz, rfl⟩
    · simp [hw, hs] at h

/-- Once burned, `transfer_authority` can never succeed. -/
theorem xfer_fails_after_burn (ctx ctx' : XferCtx) (n : Pubkey)
    (hb : ctx.accounts.whitelist_authority.data.authority = none) :
    instructions.transfer_authority.handler ctx n ≠ ok (.Ok (), ctx') := by
  intro h; have := (xfer_ok_inv ctx ctx' n h).1; rw [hb] at this; cases this

/-- `initialize_authority` always sets the authority to the signer. It is the only handler that
    can turn `none` into `some`; INIT (Anchor `init`) stops it running twice. -/
theorem init_ok (ctx ctx' : InitCtx) (h : instructions.initialize_authority.handler ctx = ok (.Ok (), ctx')) :
    ctx'.accounts.whitelist_authority.data = ⟨some ctx.accounts.signer.info.key, true⟩ := by
  unfold instructions.initialize_authority.handler at h
  simp [anchor_lang.SignerData.key, anchor_lang.accounts_regionfree.Account.Insts.CoreOpsDerefDerefMut.deref_mut] at h
  obtain ⟨-, rfl⟩ := h
  rfl

end FffProofs.Hook

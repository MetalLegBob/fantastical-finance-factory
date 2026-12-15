/- Target 90 on the live transfer hook: a hooked transfer is accepted exactly when the amount is
   positive, the mint is a Token-2022 mint, Token-2022 is mid-transfer, and the source or the
   destination token account has a correctly derived, non-empty whitelist PDA.

   Opaque (no assumption: the theorems hold whatever they return): `check_is_transferring` (H21,
   reads the source account's TransferHookAccount extension), `data_is_empty` (H11),
   `find_program_address` (H4, the PDA derivation). -/
import FffProofs.HookKeys
open Aeneas Aeneas.Std Result fff_hook
namespace FffProofs.Hook
set_option linter.unusedSimpArgs false

abbrev Pubkey := anchor_lang.Pubkey
abbrev HookCtx :=
  anchor_lang.Context instructions.transfer_hook.TransferHook instructions.transfer_hook.TransferHookBumps

/-- The whitelist PDA seeds for token account `tok`: `[b"whitelist", tok]`. -/
def wlSeeds (tok : Pubkey) : Slice (Slice U8) :=
  (Array.make 2#usize [state.whitelist_entry.WhitelistEntry.SEED_PREFIX, Array.to_slice tok]).to_slice

/-- `pda` is a correctly derived, non-empty whitelist entry for token account `tok`. -/
def WL (pda : anchor_lang.AccountInfoData) (tok : Pubkey) : Prop :=
  anchor_lang.AccountInfoData.data_is_empty pda = ok false ∧
  ∃ b, anchor_lang.Pubkey.find_program_address (wlSeeds tok) HOOK = ok (pda.key, b)

theorem bind_eq_ok_iff {α β : Type} (x : Result α) (f : α → Result β) (y : β) :
    (x >>= f) = ok y ↔ ∃ a, x = ok a ∧ f a = ok y := by
  constructor
  · intro h
    cases x with
    | ret a => exact ⟨a, rfl, by simpa using h⟩
    | vis i k => simp at h
    | div => simp at h
  · rintro ⟨a, rfl, h⟩; simpa using h

/-- The live `is_whitelisted` says yes exactly on `WL`. -/
theorem is_whitelisted_true (pda : anchor_lang.AccountInfoData) (tok : Pubkey) :
    instructions.transfer_hook.is_whitelisted pda tok = ok true ↔ WL pda tok := by
  unfold instructions.transfer_hook.is_whitelisted WL
  constructor
  · intro h
    obtain ⟨e, he, h⟩ := (bind_eq_ok_iff _ _ _).1 h
    cases e
    · simp [id_eq, lift, anchor_lang.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
        anchor_lang.AccountInfoData.impl.key, anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq] at h
      obtain ⟨⟨p, b⟩, hf, h⟩ := (bind_eq_ok_iff _ _ _).1 h
      simp at h
      exact ⟨he, b, by rw [h]; exact hf⟩
    · simp at h
  · rintro ⟨he, b, hf⟩
    simp [he, id_eq, lift, anchor_lang.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
      anchor_lang.AccountInfoData.impl.key, anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq]
    simp [wlSeeds] at hf
    simp [hf]

/-- Target 90 on the live `transfer_hook` handler (exact characterisation): it returns `Ok`
    exactly when `amount > 0`, the mint account is owned by Token-2022, the source account is
    mid-transfer (`check_is_transferring` Ok), and the source's whitelist PDA checks out, or it
    does not and the destination's does. It never changes any account. -/
theorem hook_ok_iff (ctx ctx' : HookCtx) (amount : U64) :
    instructions.transfer_hook.handler ctx amount = ok (.Ok (), ctx') ↔
      0 < amount.val ∧ ctx.accounts.mint.info.owner = T22 ∧
      instructions.transfer_hook.check_is_transferring ctx.accounts.source_token.info = ok (.Ok ()) ∧
      (instructions.transfer_hook.is_whitelisted ctx.accounts.whitelist_source.info
          ctx.accounts.source_token.info.key = ok true ∨
       (instructions.transfer_hook.is_whitelisted ctx.accounts.whitelist_source.info
          ctx.accounts.source_token.info.key = ok false ∧
        instructions.transfer_hook.is_whitelisted ctx.accounts.whitelist_destination.info
          ctx.accounts.destination_token.info.key = ok true)) ∧
      ctx' = ctx := by
  unfold instructions.transfer_hook.handler instructions.transfer_hook.check_mint_owner
  by_cases ha : 0 < amount.val
  swap
  · simp [ha, anchor_lang.error.Error.Insts.CoreConvertFromTransferHookError.from]
  by_cases hm : ctx.accounts.mint.info.owner = T22
  swap
  · simp [ha, hm, t22_eq, anchor_spl.token_interface.MintAccount.to_account_info,
      anchor_lang.OwnerRef.Insts.CoreCmpPartialEqSharedAPubkey.eq, lift,
      core.result.Result.Insts.CoreOpsTry.branch,
      anchor_lang.error.Error.Insts.CoreConvertFromTransferHookError.from,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  simp [ha, hm, t22_eq, anchor_spl.token_interface.MintAccount.to_account_info,
    anchor_lang.OwnerRef.Insts.CoreCmpPartialEqSharedAPubkey.eq,
    anchor_spl.token_interface.TokenAccountAccount.to_account_info,
    anchor_spl.token_interface.TokenAccountAccount.key, anchor_lang.UncheckedAccount.to_account_info,
    core.result.Result.Insts.CoreOpsTry.branch, lift]
  constructor
  · intro h
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok_iff _ _ _).1 h
    rcases r1 with ⟨⟨⟩⟩ | e
    swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    simp at h
    obtain ⟨bs, hbs, h⟩ := (bind_eq_ok_iff _ _ _).1 h
    refine ⟨hr1, ?_⟩
    cases bs
    · simp at h
      obtain ⟨bd, hbd, h⟩ := (bind_eq_ok_iff _ _ _).1 h
      cases bd
      · simp [anchor_lang.error.Error.Insts.CoreConvertFromTransferHookError.from] at h
      · simp at h; exact ⟨Or.inr ⟨hbs, hbd⟩, h.symm⟩
    · simp at h; exact ⟨Or.inl hbs, h.symm⟩
  · rintro ⟨hr1, hw, rfl⟩
    rcases hw with hs | ⟨hs, hd⟩
    · simp [hr1, hs]
    · simp [hr1, hs, hd]

/-- Target 90 in plain words: provided the source-side whitelist lookup returns at all (it reads
    one account and derives one PDA; neither can fail on chain), a hooked transfer is accepted
    exactly when `amount > 0`, the mint is Token-2022's, Token-2022 is mid-transfer, and the
    source or the destination has a correctly derived, non-empty whitelist entry. -/
theorem hook_ok_iff_wl (ctx ctx' : HookCtx) (amount : U64)
    (htot : ∃ b, instructions.transfer_hook.is_whitelisted ctx.accounts.whitelist_source.info
      ctx.accounts.source_token.info.key = ok b) :
    instructions.transfer_hook.handler ctx amount = ok (.Ok (), ctx') ↔
      0 < amount.val ∧ ctx.accounts.mint.info.owner = T22 ∧
      instructions.transfer_hook.check_is_transferring ctx.accounts.source_token.info = ok (.Ok ()) ∧
      (WL ctx.accounts.whitelist_source.info ctx.accounts.source_token.info.key ∨
       WL ctx.accounts.whitelist_destination.info ctx.accounts.destination_token.info.key) ∧
      ctx' = ctx := by
  rw [hook_ok_iff, ← is_whitelisted_true, ← is_whitelisted_true]
  obtain ⟨b, hb⟩ := htot
  cases b <;> simp [hb]

/-- Spoof resistance (target 90's note): under the named assumption that whitelist PDAs do not
    collide (`hinj`: two token accounts never derive the same address, i.e. sha256 collision
    resistance), one whitelist account vouches for at most one token account. -/
theorem wl_unique (hinj : ∀ t t' p b b', anchor_lang.Pubkey.find_program_address (wlSeeds t) HOOK = ok (p, b) →
      anchor_lang.Pubkey.find_program_address (wlSeeds t') HOOK = ok (p, b') → t = t')
    (pda : anchor_lang.AccountInfoData) (t t' : Pubkey) (h : WL pda t) (h' : WL pda t') : t = t' := by
  obtain ⟨-, b, hb⟩ := h; obtain ⟨-, b', hb'⟩ := h'
  exact hinj t t' _ b b' hb hb'

end FffProofs.Hook

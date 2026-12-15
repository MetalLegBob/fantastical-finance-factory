import FffProofs.VaultConvert
open Aeneas Aeneas.Std Result fff_vault
namespace FffProofs.Vault
set_option linter.unusedSimpArgs false

theorem bind_eq_ok_iff {α β : Type} (x : Result α) (f : α → Result β) (y : β) :
    (x >>= f) = ok y ↔ ∃ a, x = ok a ∧ f a = ok y := by
  constructor
  · intro h
    cases x with
    | ret a => exact ⟨a, rfl, by simpa using h⟩
    | vis i k => simp at h
    | div => simp at h
  · rintro ⟨a, rfl, h⟩; simpa using h

@[simp] theorem from_residual_same {T : Type} (e : anchor_lang.error.Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame anchor_lang.error.Error) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

abbrev ConvCtx := anchor_lang.Context instructions.convert.Convert instructions.convert.ConvertBumps

/-- The vault-config PDA's signer seeds, exactly as `convert.rs` builds them:
    `&[&[VAULT_CONFIG_SEED, &[vault_config.bump]]]`. -/
def vcSeeds (bump : U8) : Slice (Slice (Slice U8)) :=
  (Array.make 1#usize [(Array.make 2#usize [constants.VAULT_CONFIG_SEED,
    (Array.make 1#usize [bump]).to_slice]).to_slice]).to_slice

theorem convert_ok_inv (ctx ctx' : ConvCtx) (a : U64)
    (h : instructions.convert.handler ctx a = ok (.Ok (), ctx')) :
    ∃ out hin hout,
      instructions.convert.compute_output ctx.accounts.input_mint.info.key
        ctx.accounts.output_mint.info.key a = ok (.Ok out) ∧
      helpers.hook_helper.transfer_t22_checked ctx.accounts.token_program.info
        ctx.accounts.user_input_account.info ctx.accounts.input_mint.info
        ctx.accounts.vault_input.info ctx.accounts.user.info a constants.TOKEN_DECIMALS
        (Std.Array.empty (Slice (Slice U8))).to_slice hin = ok (.Ok ()) ∧
      helpers.hook_helper.transfer_t22_checked ctx.accounts.token_program.info
        ctx.accounts.vault_output.info ctx.accounts.output_mint.info
        ctx.accounts.user_output_account.info ctx.accounts.vault_config.info out
        constants.TOKEN_DECIMALS (vcSeeds ctx.accounts.vault_config.data.bump) hout = ok (.Ok ()) ∧
      ctx' = ctx := by
  unfold instructions.convert.handler at h
  rcases compute_output_cases ctx.accounts.input_mint.info.key ctx.accounts.output_mint.info.key a
    with ⟨out, hco, -⟩ | ⟨hco, -⟩
  swap
  · simp [anchor_spl.token_interface.MintAccount.key, hco, core.result.Result.Insts.CoreOpsTry.branch] at h
  simp [anchor_spl.token_interface.MintAccount.key, hco, lift, core.result.Result.Insts.CoreOpsTry.branch,
    anchor_lang.accounts_regionfree.InterfaceData.to_account_info,
    anchor_spl.token_interface.TokenAccountAccount.to_account_info,
    anchor_spl.token_interface.MintAccount.to_account_info, anchor_lang.SignerData.to_account_info,
    anchor_lang.accounts_regionfree.Account.to_account_info,
    anchor_lang.accounts_regionfree.Account.Insts.CoreOpsDerefDeref.deref] at h
  obtain ⟨mid, -, h⟩ := (bind_eq_ok_iff _ _ _).1 h
  obtain ⟨⟨hin, hout⟩, -, h⟩ := (bind_eq_ok_iff _ _ _).1 h
  obtain ⟨r1, hr1, h⟩ := (bind_eq_ok_iff _ _ _).1 h
  rcases r1 with ⟨⟨⟩⟩ | e
  swap; · simp at h
  simp at h
  obtain ⟨r2, hr2, h⟩ := (bind_eq_ok_iff _ _ _).1 h
  rcases r2 with ⟨⟨⟩⟩ | e
  swap; · simp at h
  refine ⟨out, hin, hout, hco, hr1, hr2, ?_⟩
  simp at h
  rw [← h]

theorem sub_some (x y z : U64) (h : U64.checked_sub x y = some z) :
    z.val = x.val - y.val ∧ y.val ≤ x.val := by
  have := U64.checked_sub_bv_spec x y
  rw [h] at this; simp at this; omega

set_option hygiene false in
/-- Simplify the handler hypothesis `h` with the fills. -/
macro "vault_tail" : tactic => `(tactic| (
  simp [anchor_spl.token_interface.MintAccount.key, lift, core.result.Result.Insts.CoreOpsTry.branch,
    anchor_lang.accounts_regionfree.InterfaceData.to_account_info,
    anchor_spl.token_interface.TokenAccountAccount.to_account_info,
    anchor_spl.token_interface.MintAccount.to_account_info, anchor_lang.SignerData.to_account_info,
    anchor_lang.accounts_regionfree.Account.to_account_info,
    anchor_lang.accounts_regionfree.Account.Insts.CoreOpsDerefDeref.deref,
    anchor_lang.error.Error.Insts.CoreConvertFromVaultError.from, anchor_lang.SignerData.key,
    anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq] at h
  ))

set_option hygiene false in
/-- Peel the two CPIs off `h` (after `vault_tail` and the compute step), ending in `Ok`. -/
macro "vault_peel" : tactic => `(tactic| (
  obtain ⟨mid, -, h⟩ := (bind_eq_ok_iff _ _ _).1 h
  obtain ⟨⟨hin, hout⟩, -, h⟩ := (bind_eq_ok_iff _ _ _).1 h
  obtain ⟨r1, hr1, h⟩ := (bind_eq_ok_iff _ _ _).1 h
  rcases r1 with ⟨⟨⟩⟩ | e
  swap; · simp at h
  simp at h
  obtain ⟨r2, hr2, h⟩ := (bind_eq_ok_iff _ _ _).1 h
  rcases r2 with ⟨⟨⟩⟩ | e
  swap; · simp at h
  simp at h
  ))

abbrev T1 (ctx : ConvCtx) (amt : U64) (hin : Slice anchor_lang.AccountInfoData) :=
  helpers.hook_helper.transfer_t22_checked ctx.accounts.token_program.info
    ctx.accounts.user_input_account.info ctx.accounts.input_mint.info
    ctx.accounts.vault_input.info ctx.accounts.user.info amt constants.TOKEN_DECIMALS
    (Std.Array.empty (Slice (Slice U8))).to_slice hin

abbrev T2 (ctx : ConvCtx) (out : U64) (hout : Slice anchor_lang.AccountInfoData) :=
  helpers.hook_helper.transfer_t22_checked ctx.accounts.token_program.info
    ctx.accounts.vault_output.info ctx.accounts.output_mint.info
    ctx.accounts.user_output_account.info ctx.accounts.vault_config.info out
    constants.TOKEN_DECIMALS (vcSeeds ctx.accounts.vault_config.data.bump) hout

theorem convert_v2_ok_inv (ctx ctx' : ConvCtx) (a minOut pre : U64)
    (h : instructions.convert_v2.handler ctx a minOut pre = ok (.Ok (), ctx')) :
    ctx.accounts.user_input_account.owner = ctx.accounts.user.info.key ∧
    ∃ eff out hin hout,
      (0 < a.val → eff = a) ∧
      (a.val = 0 → 0 < pre.val →
        eff.val = ctx.accounts.user_input_account.amount.val - pre.val ∧
        pre.val ≤ ctx.accounts.user_input_account.amount.val) ∧
      (a.val = 0 → pre.val = 0 → eff = ctx.accounts.user_input_account.amount) ∧
      minOut.val ≤ out.val ∧
      instructions.convert.compute_output ctx.accounts.input_mint.info.key
        ctx.accounts.output_mint.info.key eff = ok (.Ok out) ∧
      T1 ctx eff hin = ok (.Ok ()) ∧ T2 ctx out hout = ok (.Ok ()) ∧ ctx' = ctx := by
  unfold instructions.convert_v2.handler at h
  by_cases hown : ctx.accounts.user_input_account.owner = ctx.accounts.user.info.key
  swap
  · simp [anchor_lang.SignerData.key, anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq, hown,
      anchor_lang.error.Error.Insts.CoreConvertFromVaultError.from] at h
  refine ⟨hown, ?_⟩
  vault_tail
  simp only [hown, ite_true] at h
  by_cases ha : 0 < a.val
  · -- exact mode
    simp only [ha, ite_true] at h
    rcases compute_output_cases ctx.accounts.input_mint.info.key ctx.accounts.output_mint.info.key a
      with ⟨out, hco, -⟩ | ⟨hco, -⟩
    swap; · simp [hco] at h
    simp only [hco] at h
    by_cases hm : minOut.val ≤ out.val
    swap; · simp [hm] at h
    simp [hm] at h
    vault_peel
    exact ⟨a, out, hin, hout, fun _ => rfl, by omega, by omega, hm, hco, hr1, hr2, h.symm⟩
  simp only [ha, ite_false] at h
  have ha0 : a.val = 0 := by omega
  by_cases hp : 0 < pre.val
  · -- delta mode
    simp only [hp, ite_true] at h
    rcases hs : U64.checked_sub ctx.accounts.user_input_account.amount pre with _ | d
    · simp [hs, core.option.Option.ok_or, anchor_lang.error.Error.Insts.CoreConvertFromVaultError.from,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    obtain ⟨hdv, hle⟩ := sub_some _ _ _ hs
    simp [hs, core.option.Option.ok_or] at h
    by_cases hd : 0 < d.val
    swap; · simp [hd] at h
    simp only [hd, ite_true] at h
    rcases compute_output_cases ctx.accounts.input_mint.info.key ctx.accounts.output_mint.info.key d
      with ⟨out, hco, -⟩ | ⟨hco, -⟩
    swap; · simp [hco] at h
    simp only [hco] at h
    by_cases hm : minOut.val ≤ out.val
    swap; · simp [hm] at h
    simp [hm] at h
    vault_peel
    exact ⟨d, out, hin, hout, by omega, fun _ _ => ⟨hdv, hle⟩, by omega, hm, hco, hr1, hr2, h.symm⟩
  · -- convert-all mode
    simp only [hp, ite_false] at h
    have hp0 : pre.val = 0 := by omega
    by_cases hb : 0 < ctx.accounts.user_input_account.amount.val
    swap; · simp [hb] at h
    simp only [hb, ite_true] at h
    rcases compute_output_cases ctx.accounts.input_mint.info.key ctx.accounts.output_mint.info.key
      ctx.accounts.user_input_account.amount with ⟨out, hco, -⟩ | ⟨hco, -⟩
    swap; · simp [hco] at h
    simp only [hco] at h
    by_cases hm : minOut.val ≤ out.val
    swap; · simp [hm] at h
    simp [hm] at h
    vault_peel
    exact ⟨_, out, hin, hout, by omega, by omega, fun _ _ => rfl, hm, hco, hr1, hr2, h.symm⟩

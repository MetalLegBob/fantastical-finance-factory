/- Target 93 (R): can a third-party pool operate untaxed? Answer from the live code: YES, through
   the conversion vault. SECURITY-RELEVANT; documented only (nothing acted on; the ruling is the
   owner's, DEC-345 / DEC-352).

   Two live facts, proven here, and one chain fact:
   (a) `convert_accepts_any_output`: the live `convert` succeeds for ANY `user_output_account`
       (the code and its Anchor constraints put no owner check on it), and for ANY signer `user`,
       including a third-party program's PDA signing through CPI (`invoke_signed`).
   (b) `hook_accepts_from_whitelisted` / `hook_accepts_to_whitelisted`: the live hook accepts a
       transfer whose source (or destination) is whitelisted, whatever the other side is.
   (c) Chain, 2026-12-14 slot 481577116: the vault's three token accounts are whitelisted (their
       whitelist PDAs `5aMw7AD3…`, `Dt7L1srS…`, `HGrtgLRv…` exist, owned by the hook program).

   The sequence. Pool program P, PDA `pp`, token accounts PZ (ZIG) and PM (MOTION) owned by `pp`,
   neither whitelisted. Vault ZIG account `Gh9QHMY3…`, MOTION account `DBMaWgfU…`.
   * Trader BUYS ZIG with SOL, one transaction: P takes the trader's SOL (System transfer: no hook),
     then CPIs `vault.convert(user = pp [invoke_signed], user_input_account = PM,
     input_mint = MOTION, output_mint = ZIG, vault_input = DBMaWgfU…, vault_output = Gh9QHMY3…,
     user_output_account = trader's ZIG account, amount_in = m)`. Leg 1 PM → vault: destination
     whitelisted, hook accepts (b). Leg 2 vault → trader: source whitelisted, hook accepts (b).
     The trader receives 100·m ZIG. The Tax program is never called.
   * Trader SELLS ZIG for SOL, one transaction: ix 1 `vault.convert(user = trader,
     user_input_account = trader's ZIG, user_output_account = PM, ZIG → MOTION, amount_in = z)`;
     ix 2 P checks PM grew by z/100 and pays SOL. Loss to the trader: z mod 100 raw units.
   * The same works for ZAG, and for MOTION/SOL (P holds ZIG inventory and converts the other
     way). -/
import FffProofs.VaultSupply
import FffProofs.HookRun
open Aeneas Aeneas.Std Result
namespace FffProofs.Relay
set_option linter.unusedSimpArgs false

open fff_vault FffProofs.Vault in
/-- (a) The live `convert` returns Ok whenever the conversion is one the spec allows and both
    token CPIs succeed. There is no hypothesis on `user_output_account` (whose account it is) or
    on who `user` is: any destination, any signer. -/
theorem convert_accepts_any_output (ctx : ConvCtx) (a out : U64)
    (hco : instructions.convert.compute_output ctx.accounts.input_mint.info.key
      ctx.accounts.output_mint.info.key a = ok (.Ok out))
    (h1 : ∀ hk, T1 ctx a hk = ok (.Ok ())) (h2 : ∀ hk, T2 ctx out hk = ok (.Ok ())) :
    instructions.convert.handler ctx a = ok (.Ok (), ctx) := by
  unfold instructions.convert.handler
  obtain ⟨m, hm, hmv⟩ := UScalar.div_spec (Slice.len ctx.remaining_accounts) (y := 2#usize) (by simp)
  have hle : m.val ≤ ctx.remaining_accounts.length := by
    simp at hmv; simp only [Slice.length]; omega
  simp only [T1, T2, vcSeeds] at h1 h2
  simp [anchor_spl.token_interface.MintAccount.key, hco, hm, lift, core.slice.Slice.split_at, hle,
    core.result.Result.Insts.CoreOpsTry.branch,
    anchor_lang.accounts_regionfree.InterfaceData.to_account_info,
    anchor_spl.token_interface.TokenAccountAccount.to_account_info,
    anchor_spl.token_interface.MintAccount.to_account_info, anchor_lang.SignerData.to_account_info,
    anchor_lang.accounts_regionfree.Account.to_account_info,
    anchor_lang.accounts_regionfree.Account.Insts.CoreOpsDerefDeref.deref, h1, h2]

open fff_hook FffProofs.Hook in
/-- (b) The live hook accepts any transfer out of a whitelisted account (any destination). -/
theorem hook_accepts_from_whitelisted (ctx : HookCtx) (x : U64) (hx : 0 < x.val)
    (hm : ctx.accounts.mint.info.owner = T22)
    (ht : instructions.transfer_hook.check_is_transferring ctx.accounts.source_token.info = ok (.Ok ()))
    (hs : WL ctx.accounts.whitelist_source.info ctx.accounts.source_token.info.key) :
    instructions.transfer_hook.handler ctx x = ok (.Ok (), ctx) :=
  (hook_ok_iff ctx ctx x).2 ⟨hx, hm, ht, Or.inl ((is_whitelisted_true _ _).2 hs), rfl⟩

open fff_hook FffProofs.Hook in
/-- (b) The live hook accepts any transfer into a whitelisted account from a non-whitelisted one
    (the source's lookup answering "no"). -/
theorem hook_accepts_to_whitelisted (ctx : HookCtx) (x : U64) (hx : 0 < x.val)
    (hm : ctx.accounts.mint.info.owner = T22)
    (ht : instructions.transfer_hook.check_is_transferring ctx.accounts.source_token.info = ok (.Ok ()))
    (hs : instructions.transfer_hook.is_whitelisted ctx.accounts.whitelist_source.info
      ctx.accounts.source_token.info.key = ok false)
    (hd : WL ctx.accounts.whitelist_destination.info ctx.accounts.destination_token.info.key) :
    instructions.transfer_hook.handler ctx x = ok (.Ok (), ctx) :=
  (hook_ok_iff ctx ctx x).2 ⟨hx, hm, ht, Or.inr ⟨hs, (is_whitelisted_true _ _).2 hd⟩, rfl⟩

end FffProofs.Relay

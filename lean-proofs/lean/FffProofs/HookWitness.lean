/- Non-vacuity for the hook theorems (targets 90, 91, 92) and the relay (93): concrete contexts on
   which the live handlers return Ok, and runs on which every hypothesis holds at once. Where a
   handler calls an opaque function (`Clock::get`, `data_is_empty`, `find_program_address`,
   `check_is_transferring`, the vault's token CPI), the witness assumes that call returns what it
   does on chain, as the staking witnesses do for their CPI. -/
import FffProofs.VaultRelay
import FffProofs.VaultWitness
open Aeneas Aeneas.Std Result fff_hook
namespace FffProofs.Hook.Witness
open FffProofs.Hook
set_option linter.unusedSimpArgs false

def key (n : U8) : Pubkey := Array.make 32#usize (List.replicate 32 n) (by simp)
def SQ : Pubkey := key 1#u8
def NEW : Pubkey := key 2#u8
def ADDR : Pubkey := key 3#u8
def info (k : Pubkey) : anchor_lang.AccountInfoData := ⟨k, 0#u64, false, false, key 0#u8⟩

def wa (a : Option Pubkey) : anchor_lang.accounts_regionfree.Account state.whitelist_authority.WhitelistAuthority :=
  ⟨⟨a, true⟩, info (key 4#u8), ()⟩

def burnCtx (a : Option Pubkey) : BurnCtx := ⟨key 9#u8, ⟨⟨info SQ⟩, wa a⟩, ⟨0#u8, 0#u8⟩,
  (Std.Array.empty anchor_lang.AccountInfoData).to_slice, ()⟩

theorem burn_reachable : instructions.burn_authority.handler (burnCtx (some SQ)) = ok (.Ok (), burnCtx none) := by
  simp [instructions.burn_authority.handler, burnCtx, wa, info,
    anchor_lang.accounts_regionfree.Account.Insts.CoreOpsDerefDeref.deref, anchor_lang.SignerData.key,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq, anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
    anchor_lang.accounts_regionfree.Account.Insts.CoreOpsDerefDerefMut.deref_mut]

theorem burn_idempotent : instructions.burn_authority.handler (burnCtx none) = ok (.Ok (), burnCtx none) := by
  simp [instructions.burn_authority.handler, burnCtx, wa,
    anchor_lang.accounts_regionfree.Account.Insts.CoreOpsDerefDeref.deref]

def xferCtx : XferCtx := ⟨key 9#u8, ⟨⟨info SQ⟩, wa (some SQ)⟩, ⟨0#u8, 0#u8⟩,
  (Std.Array.empty anchor_lang.AccountInfoData).to_slice, ()⟩

theorem xfer_reachable : ∃ ctx', instructions.transfer_authority.handler xferCtx NEW = ok (.Ok (), ctx') ∧
    ctx'.accounts.whitelist_authority.data.authority = some NEW := by
  have hz : ¬ NEW = Array.make 32#usize (List.replicate 32 0#u8) (by simp) := by decide
  simp [ZERO] at hz
  simp [instructions.transfer_authority.handler, xferCtx, wa, info, hz,
      anchor_lang.Pubkey.Insts.CoreDefaultDefault.default, core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default, anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
      anchor_lang.accounts_regionfree.Account.Insts.CoreOpsDerefDeref.deref, anchor_lang.SignerData.key,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.option.Option.unwrap,
      anchor_lang.accounts_regionfree.Account.Insts.CoreOpsDerefDerefMut.deref_mut]

def addCtx : AddCtx := ⟨key 9#u8, ⟨⟨info SQ⟩, wa (some SQ), ⟨⟨ZERO, 0#i64⟩, info (key 5#u8), ()⟩,
  ⟨info ADDR, ()⟩, ⟨()⟩⟩, ⟨0#u8, 0#u8, 0#u8, 0#u8, 0#u8⟩,
  (Std.Array.empty anchor_lang.AccountInfoData).to_slice, ()⟩

theorem add_reachable (c : anchor_lang.Clock) (hclk : anchor_lang.Clock.get = ok (.Ok c)) :
    ∃ ctx', instructions.add_whitelist_entry.handler addCtx = ok (.Ok (), ctx') ∧
      ctx'.accounts.whitelist_entry.data.address = ADDR ∧
      ctx'.accounts.whitelist_authority.data.authority = some SQ := by
  have hz : ¬ ADDR = Array.make 32#usize (List.replicate 32 0#u8) (by simp) := by decide
  simp [ZERO] at hz
  simp [instructions.add_whitelist_entry.handler, addCtx, wa, info, hz, hclk,
    anchor_lang.UncheckedAccount.key, anchor_lang.Pubkey.Insts.CoreDefaultDefault.default,
    core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq, anchor_lang.system_program.ID,
    anchor_lang.accounts_regionfree.Account.Insts.CoreOpsDerefDeref.deref, anchor_lang.SignerData.key,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.result.Result.Insts.CoreOpsTry.branch,
    anchor_lang.accounts_regionfree.Account.Insts.CoreOpsDerefDerefMut.deref_mut]

def initCtx : InitCtx := ⟨key 9#u8, ⟨⟨info SQ⟩, ⟨⟨none, false⟩, info (key 4#u8), ()⟩, ⟨()⟩,
  ⟨⟨some SQ⟩, info (key 6#u8), ()⟩, ⟨()⟩⟩, ⟨0#u8, 0#u8, 0#u8, 0#u8, 0#u8⟩,
  (Std.Array.empty anchor_lang.AccountInfoData).to_slice, ()⟩

theorem init_reachable : ∃ ctx', instructions.initialize_authority.handler initCtx = ok (.Ok (), ctx') := by
  simp [instructions.initialize_authority.handler, anchor_lang.SignerData.key,
    anchor_lang.accounts_regionfree.Account.Insts.CoreOpsDerefDerefMut.deref_mut]

/-- Non-vacuity of target 91 (`hook_admin_forever`): a run (add an entry, then burn) from an
    initialised world; the whitelist grew and the authority ends burned. -/
theorem admin_run_not_vacuous (c : anchor_lang.Clock) (hclk : anchor_lang.Clock.get = ok (.Ok c)) :
    Relation.ReflTransGen HStep ⟨some SQ, ∅, true⟩ ⟨none, {ADDR}, true⟩ := by
  obtain ⟨ctx', h, ha, hs⟩ := add_reachable c hclk
  refine Relation.ReflTransGen.tail (b := ⟨some SQ, {ADDR}, true⟩)
    (Relation.ReflTransGen.single (Or.inl ⟨addCtx, ctx', h, rfl, hs.symm, ?_, rfl⟩))
    (Or.inr (Or.inl ⟨burnCtx (some SQ), burnCtx none, burn_reachable, rfl, rfl, rfl, rfl⟩))
  simp [ha]

def SRC : Pubkey := key 10#u8
def DST : Pubkey := key 11#u8
def PDA : Pubkey := key 12#u8

def hookCtx : HookCtx := ⟨HOOK, ⟨⟨key 13#u8, key 14#u8, 5#u64, info SRC⟩, ⟨6#u8, ⟨key 13#u8, 0#u64, false, false, T22⟩⟩,
  ⟨key 13#u8, key 15#u8, 0#u64, info DST⟩, ⟨info (key 14#u8), ()⟩, ⟨info (key 16#u8), ()⟩,
  ⟨info PDA, ()⟩, ⟨info (key 17#u8), ()⟩⟩, ⟨0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8⟩,
  (Std.Array.empty anchor_lang.AccountInfoData).to_slice, ()⟩

/-- Non-vacuity of target 90 (`hook_ok_iff`, `hook_ok_iff_wl`): given the opaque lookups answer
    as on chain for a whitelisted source (its whitelist PDA is non-empty and derives to that
    address; Token-2022 is mid-transfer), the live hook accepts a 3-unit transfer. -/
theorem hook_not_vacuous (b : U8)
    (hde : anchor_lang.AccountInfoData.data_is_empty (info PDA) = ok false)
    (hf : anchor_lang.Pubkey.find_program_address (wlSeeds SRC) HOOK = ok (PDA, b))
    (ht : instructions.transfer_hook.check_is_transferring (info SRC) = ok (.Ok ())) :
    instructions.transfer_hook.handler hookCtx 3#u64 = ok (.Ok (), hookCtx) := by
  have hwl : WL hookCtx.accounts.whitelist_source.info hookCtx.accounts.source_token.info.key :=
    ⟨hde, b, hf⟩
  exact FffProofs.Relay.hook_accepts_from_whitelisted hookCtx 3#u64 (by simp) rfl ht hwl

/-- Start of the target-92 witness run: initialised hook, `SRC` whitelisted, `SRC` holds 10. -/
def w0 : RW := ⟨⟨some SQ, {SRC}, true⟩, fun k => if k = SRC then 10 else 0⟩
/-- After the hooked transfer of 3 from `SRC` to `DST`. -/
def w1 : RW := ⟨⟨some SQ, {SRC}, true⟩, fun k => if k = SRC then 7 else if k = DST then 3 else 0⟩

/-- Non-vacuity of target 92 (`run_counterparty`, `tstep_counterparty`): with the opaque lookups
    answering as on chain (SRC's whitelist PDA is non-empty and correctly derived; DST's whitelist
    account is empty; Token-2022 is mid-transfer), the run `w0 → w1` (one hooked transfer)
    satisfies every hypothesis of `run_counterparty` for `k = DST`: the hook is initialised, DST is
    NOT in the run's whitelist, and DST's balance changes (0 → 3). The theorem's conclusion is met
    by that transfer, whose own source SRC is in the whitelist. -/
theorem counterparty_not_vacuous (b : U8)
    (hde : anchor_lang.AccountInfoData.data_is_empty (info PDA) = ok false)
    (hf : anchor_lang.Pubkey.find_program_address (wlSeeds SRC) HOOK = ok (PDA, b))
    (hdd : anchor_lang.AccountInfoData.data_is_empty (info (key 17#u8)) = ok true)
    (ht : instructions.transfer_hook.check_is_transferring (info SRC) = ok (.Ok ())) :
    Relation.ReflTransGen RStep w0 w1 ∧ TStep w0 w1 hookCtx 3#u64 ∧ w0.adm.init = true ∧
      DST ∉ w1.adm.wl ∧ w1.bal DST ≠ w0.bal DST ∧
      hookCtx.accounts.destination_token.info.key = DST ∧
      hookCtx.accounts.source_token.info.key ∈ w0.adm.wl := by
  have hwl : WL hookCtx.accounts.whitelist_source.info hookCtx.accounts.source_token.info.key :=
    ⟨hde, b, hf⟩
  have hh := hook_not_vacuous b hde hf ht
  have hsd : SRC ≠ DST := by decide
  have hst : TStep w0 w1 hookCtx 3#u64 := by
    refine ⟨hh, ⟨true, (is_whitelisted_true _ _).2 hwl⟩, fun _ => by simp [w0, hookCtx, info],
      fun hd => ?_, rfl, ?_⟩
    · obtain ⟨he, -⟩ := hd
      have e : hookCtx.accounts.whitelist_destination.info = info (key 17#u8) := rfl
      rw [e, hdd] at he; simp at he
    · simp only [Moved, hookCtx, info, w0, w1, if_neg hsd]
      refine ⟨by simp, by simp [Ne.symm hsd], fun k h1 h2 => by simp [h1, h2]⟩
  refine ⟨Relation.ReflTransGen.single (Or.inr ⟨_, _, hst⟩), hst, rfl, ?_, ?_, rfl, by simp [w0, hookCtx, info]⟩
  · simp only [w1, Set.mem_singleton_iff]; exact Ne.symm hsd
  · simp [w0, w1, Ne.symm hsd]

end FffProofs.Hook.Witness

namespace FffProofs.Relay.Witness
open fff_vault FffProofs.Vault FffProofs.Vault.Witness

def POOL : Pubkey := key 20#u8

/-- The witness conversion, but paying out into an account owned by a third party (`POOL`). -/
def ctxPool : ConvCtx :=
  { ctx0 with accounts := { ctx0.accounts with user_output_account := ⟨PROFIT, POOL, 0#u64, info UO⟩ } }

/-- Non-vacuity of target 93 (a): the live `convert` pays out into an account owned by someone
    other than the signer. -/
theorem relay_not_vacuous
    (hcpi : ∀ a b c d e f g h i, helpers.hook_helper.transfer_t22_checked a b c d e f g h i
      = ok (.Ok ())) :
    instructions.convert.handler ctxPool 250#u64 = ok (.Ok (), ctxPool) ∧
    ctxPool.accounts.user_output_account.owner ≠ ctxPool.accounts.user.info.key := by
  obtain ⟨out, -, -, hco, -⟩ := convert_ok_inv ctx0 ctx0 250#u64 (convert_reachable hcpi)
  refine ⟨FffProofs.Relay.convert_accepts_any_output ctxPool 250#u64 out hco
    (fun _ => hcpi _ _ _ _ _ _ _ _ _) (fun _ => hcpi _ _ _ _ _ _ _ _ _), ?_⟩
  show POOL ≠ U
  decide

end FffProofs.Relay.Witness

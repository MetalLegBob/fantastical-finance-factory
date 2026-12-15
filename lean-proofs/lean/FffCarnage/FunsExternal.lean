/- Hand-written fills for the items Aeneas leaves opaque in the Carnage model (epoch program,
   batch carnage). Each is listed in docs/batch-carnage.md (gaps C1-C19). A `def` is a TRUST
   ASSUMPTION that it matches the Rust it stands for (Rust `core`, or the stand-in's Rust body);
   an `opaque` adds no assumption: proofs cannot see its value, so every theorem holds for ANY
   result it returns. -/
module
public import Aeneas
public import FffCarnage.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.style.setOption false
set_option linter.style.longLine false
open fff_carnage
namespace fff_carnage

/-! ## Rust `core` -/

/-- Gap C1. `<u64 as TryFrom<u128>>::try_from`: `Ok` when the value fits, else `Err`. Aeneas's
    own generic model (as AMM gap A1). -/
@[rust_fun
  "core::convert::num::{core::convert::TryFrom<u64, u128, core::num::error::TryFromIntError>}::try_from"]
def U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from
  (i : Std.U128) : Result (core.result.Result Std.U64 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U64 i

/-- Gap C2. `RangeInclusive::contains` (as AMM gap A2): `start <= item && item <= end` (or
    `< end` when exhausted), short-circuiting. -/
@[rust_fun
  "core::ops::range::{core::ops::range::RangeInclusive<@Idx>}::contains"]
def core.ops.range.RangeInclusive.contains
  {Idx : Type _} {U : Type _} (cmpPartialOrdInst : core.cmp.PartialOrd Idx Idx)
  (cmpPartialOrdInst1 : core.cmp.PartialOrd Idx U) (cmpPartialOrdInst2 :
  core.cmp.PartialOrd U Idx) (r : core.ops.range.RangeInclusive Idx) (item : U) :
  Result Bool := do
  let lo ← cmpPartialOrdInst1.le r.start item
  if lo then
    if r.exhausted then cmpPartialOrdInst2.lt item r.«end»
    else cmpPartialOrdInst2.le item r.«end»
  else ok false

/-- Gap C3. `Option::and_then` (library/core/src/option.rs): `None` stays `None`; `Some x`
    calls the closure on `x`. -/
@[rust_fun "core::option::{core::option::Option<@T>}::and_then"]
def core.option.Option.and_then
  {T : Type _} {U : Type _} {F : Type _} (opsfunctionFnOnceFTupleTOptionInst :
  core.ops.function.FnOnce F T (Option U)) (o : Option T) (f : F) : Result (Option U) :=
  match o with
  | none => ok none
  | some x => opsfunctionFnOnceFTupleTOptionInst.call_once f x

/-! ## Stand-in bodies (`rust/stand-ins-carnage`) -/

/-- Gap C4. `Pubkey == Pubkey` (derived `PartialEq` on 32 bytes): byte-wise equality. -/
@[rust_fun
  "anchor_lang::{core::cmp::PartialEq<anchor_lang::Pubkey, anchor_lang::Pubkey>}::eq"]
def anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq
  (a b : anchor_lang.Pubkey) : Result Bool :=
  Aeneas.Std.Result.ok (decide (a = b))

/-- Gap C5. `Pubkey::default()` (derived `Default` on 32 bytes): the all-zero key. -/
@[rust_fun "anchor_lang::{core::default::Default<anchor_lang::Pubkey>}::default"]
def anchor_lang.Pubkey.Insts.CoreDefaultDefault.default : Result anchor_lang.Pubkey :=
  Aeneas.Std.Result.ok (Array.make 32#usize (List.replicate 32 0#u8))

/-- Gap C6. `Clock::get()` — `opaque`: every theorem holds for any clock (or an error). -/
@[rust_fun "anchor_lang::{anchor_lang::Clock}::get"]
opaque anchor_lang.Clock.get : Result (core.result.Result anchor_lang.Clock anchor_lang.error.Error) :=
  Aeneas.Std.Result.ok (core.result.Result.Ok ⟨0#u64, 0#i64⟩)

/-- Gap C7. `AccountInfo::key` (stand-in). -/
@[rust_fun "anchor_lang::{anchor_lang::AccountInfoData}::key"]
def anchor_lang.AccountInfoData.impl.key (a : anchor_lang.AccountInfoData) : Result anchor_lang.Pubkey :=
  Aeneas.Std.Result.ok a.key

/-- Gap C8. `AccountInfo::lamports` (stand-in). -/
@[rust_fun "anchor_lang::{anchor_lang::AccountInfoData}::lamports"]
def anchor_lang.AccountInfoData.impl.lamports (a : anchor_lang.AccountInfoData) : Result Std.U64 :=
  Aeneas.Std.Result.ok a.lamports

/-- Gap C9. `AccountMeta::new` (writable), as the real constructor. -/
@[rust_fun
  "anchor_lang::solana_program::instruction::{anchor_lang::solana_program::instruction::AccountMeta}::new"]
def anchor_lang.solana_program.instruction.AccountMeta.new (pubkey : anchor_lang.Pubkey)
    (is_signer : Bool) : Result anchor_lang.solana_program.instruction.AccountMeta :=
  Aeneas.Std.Result.ok { pubkey, is_signer, is_writable := true }

/-- Gap C10. `AccountMeta::new_readonly`, as the real constructor. -/
@[rust_fun
  "anchor_lang::solana_program::instruction::{anchor_lang::solana_program::instruction::AccountMeta}::new_readonly"]
def anchor_lang.solana_program.instruction.AccountMeta.new_readonly (pubkey : anchor_lang.Pubkey)
    (is_signer : Bool) : Result anchor_lang.solana_program.instruction.AccountMeta :=
  Aeneas.Std.Result.ok { pubkey, is_signer, is_writable := false }

/-- Gap C11. `invoke_signed` (the CPI) — `opaque`: any outcome. What the called program does
    (e.g. Token-2022 `Burn`) is stated as a named assumption where a theorem needs it. -/
@[rust_fun "anchor_lang::solana_program::program::invoke_signed"]
opaque anchor_lang.solana_program.program.invoke_signed :
    anchor_lang.solana_program.instruction.Instruction → Slice anchor_lang.AccountInfoData →
    Slice (Slice (Slice Std.U8)) → Result (core.result.Result Unit anchor_lang.error.Error) :=
  fun _ _ _ => Aeneas.Std.Result.ok (core.result.Result.Ok ())

/-- Gap C12. `Account::to_account_info` (stand-in): the account's `AccountInfo`. -/
@[rust_fun "anchor_lang::{anchor_lang::Account<'info, @T>}::to_account_info"]
def anchor_lang.Account.to_account_info {T : Type _} (a : anchor_lang.Account T) :
    Result anchor_lang.AccountInfoData :=
  Aeneas.Std.Result.ok a.info

/-- Gap C13. `Account::key` (stand-in): the account's key. -/
@[rust_fun "anchor_lang::{anchor_lang::Account<'info, @T>}::key"]
def anchor_lang.Account.key {T : Type _} (a : anchor_lang.Account T) : Result anchor_lang.Pubkey :=
  Aeneas.Std.Result.ok a.info.key

/-- Gap C14. `InterfaceAccount::to_account_info` (stand-in). -/
@[rust_fun "anchor_lang::{anchor_lang::InterfaceAccount<'info, @T>}::to_account_info"]
def anchor_lang.InterfaceAccount.to_account_info {T : Type _} (a : anchor_lang.InterfaceAccount T) :
    Result anchor_lang.AccountInfoData :=
  Aeneas.Std.Result.ok a.info

/-- Gap C15. `<InterfaceAccount<T> as Deref>::deref` (stand-in): the deserialised account. -/
@[rust_fun
  "anchor_lang::{core::ops::deref::Deref<anchor_lang::InterfaceAccount<'info, @T>, @T>}::deref"]
def anchor_lang.InterfaceAccount.Insts.CoreOpsDerefDeref.deref
  {T : Type _} (a : anchor_lang.InterfaceAccount T) : Result T :=
  Aeneas.Std.Result.ok a.data

/-- Gap C16. `Interface::key` (stand-in): the program account's key. -/
@[rust_fun "anchor_lang::{anchor_lang::Interface<'info, @T>}::key"]
def anchor_lang.Interface.key {T : Type _} (a : anchor_lang.Interface T) : Result anchor_lang.Pubkey :=
  Aeneas.Std.Result.ok a.info.key

/-- Gap C17. `<Account<T> as Deref>::deref` (stand-in): the account data. -/
@[rust_fun
  "anchor_lang::{core::ops::deref::Deref<anchor_lang::Account<'info, @T>, @T>}::deref"]
def anchor_lang.Account.Insts.CoreOpsDerefDeref.deref
  {T : Type _} (a : anchor_lang.Account T) : Result T :=
  Aeneas.Std.Result.ok a.data

/-- Gap C18. `<Account<T> as DerefMut>::deref_mut` (stand-in): the data and its write-back. -/
@[rust_fun
  "anchor_lang::{core::ops::deref::DerefMut<anchor_lang::Account<'info, @T>, @T>}::deref_mut"]
def anchor_lang.Account.Insts.CoreOpsDerefDerefMut.deref_mut
  {T : Type _} (a : anchor_lang.Account T) : Result (T × (T → anchor_lang.Account T)) :=
  Aeneas.Std.Result.ok (a.data, fun d => { a with data := d })

/-! ## Model plumbing -/

/-- Gap C19. The discriminant read of `CarnageAction` (`#[repr(u8)]`, enums.rs:59-66:
    None = 0, Burn = 1, Sell = 2). Aeneas generates this via `@[discriminant u8]`, but names the
    instance at the root, where it collides with FffEpoch's identical enum; scripts/extract.sh
    drops the attribute and this is the same instance, named inside `fff_carnage`. -/
def state.enums.CarnageAction.read_discriminant : state.enums.CarnageAction → Std.U8
  | .None => 0#u8
  | .Burn => 1#u8
  | .Sell => 2#u8

instance instDiscriminantCarnageActionU8 : Std.Discriminant state.enums.CarnageAction Std.U8 :=
  ⟨state.enums.CarnageAction.read_discriminant⟩

end fff_carnage

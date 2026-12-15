/- Hand-written fills for the items Aeneas leaves opaque in the staking model. Each is listed in
   docs/gap-report.md. -/
module
public import Aeneas
public import FffStaking.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.style.setOption false
set_option linter.style.longLine false
open fff_staking
namespace fff_staking

/-- Gap S1. `<u64 as TryFrom<u128>>::try_from`: same fill as gap 1 of the AMM/tax model
    (Aeneas's own generic `core.num.tryFromUScalar`). -/
@[rust_fun
  "core::convert::num::{core::convert::TryFrom<u64, u128, core::num::error::TryFromIntError>}::try_from"]
def U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from
  (i : Std.U128) : Result (core.result.Result Std.U64 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U64 i

/-- Gap S2. `Clock::get()` (stand-in for the Clock sysvar). Declared `opaque`: proofs cannot see
    its value, so every theorem holds for ANY result, success or failure, and any slot. This
    adds no axiom (the `:=` value only shows the type is inhabited and is hidden from proofs). -/
@[rust_fun "anchor_lang::{anchor_lang::Clock}::get"]
opaque anchor_lang.Clock.get : Result (core.result.Result anchor_lang.Clock anchor_lang.error.Error) :=
  Aeneas.Std.Result.ok (core.result.Result.Ok ⟨0#u64, 0#i64⟩)

/-- Gap S3. `<Account<T> as Deref>::deref` (stand-in): the account data, as Anchor's `Account`
    derefs to its deserialised data. Same as the stand-in's Rust body. -/
@[rust_fun
  "anchor_lang::{core::ops::deref::Deref<anchor_lang::Account<'info, @T>, @T>}::deref"]
def anchor_lang.Account.Insts.CoreOpsDerefDeref.deref
  {T : Type _} (a : anchor_lang.Account T) : Result T :=
  Aeneas.Std.Result.ok a.data

/-- Gap S4. `<Account<T> as DerefMut>::deref_mut` (stand-in): the data, and the write-back that
    puts the updated data into the account. Same as the stand-in's Rust body. -/
@[rust_fun
  "anchor_lang::{core::ops::deref::DerefMut<anchor_lang::Account<'info, @T>, @T>}::deref_mut"]
def anchor_lang.Account.Insts.CoreOpsDerefDerefMut.deref_mut
  {T : Type _} (a : anchor_lang.Account T) : Result (T × (T → anchor_lang.Account T)) :=
  Aeneas.Std.Result.ok (a.data, fun d => { a with data := d })

/-- Gap S8. `Pubkey == Pubkey` (derived `PartialEq` on 32 bytes): byte-wise equality. -/
@[rust_fun
  "anchor_lang::{core::cmp::PartialEq<anchor_lang::Pubkey, anchor_lang::Pubkey>}::eq"]
def anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq
  (a b : anchor_lang.Pubkey) : Result Bool :=
  Aeneas.Std.Result.ok (decide (a = b))

/-- Gap S9. `SignerData::key` (stand-in): the signer's key. Same as the stand-in's Rust body. -/
@[rust_fun "anchor_lang::{anchor_lang::SignerData}::key"]
def anchor_lang.SignerData.key (s : anchor_lang.SignerData) : Result anchor_lang.Pubkey :=
  Aeneas.Std.Result.ok s.info.key

/-- Gap S10. `SignerData::lamports` (stand-in): the signer's lamport balance. -/
@[rust_fun "anchor_lang::{anchor_lang::SignerData}::lamports"]
def anchor_lang.SignerData.lamports (s : anchor_lang.SignerData) : Result Std.U64 :=
  Aeneas.Std.Result.ok s.info.lamports

/-- Gap S11. `SignerData::try_borrow_mut_lamports` (stand-in): hands out the balance; the write-back
    stores whatever the caller leaves in it. Never fails (see `LamportsBorrow` in the stand-in). -/
@[rust_fun
  "anchor_lang::{anchor_lang::SignerData}::try_borrow_mut_lamports"]
def anchor_lang.SignerData.try_borrow_mut_lamports (s : anchor_lang.SignerData) :
    Result (anchor_lang.LamportsBorrow × (anchor_lang.LamportsBorrow → anchor_lang.SignerData)) :=
  Aeneas.Std.Result.ok (⟨s.info.lamports⟩, fun b => { s with info := { s.info with lamports := b.r } })

/-- Gap S12. `AccountInfo::lamports` (stand-in). -/
@[rust_fun "anchor_lang::{anchor_lang::AccountInfoData}::lamports"]
def anchor_lang.AccountInfoData.impl.lamports (a : anchor_lang.AccountInfoData) : Result Std.U64 :=
  Aeneas.Std.Result.ok a.lamports

/-- Gap S13. `AccountInfo::try_borrow_mut_lamports` (stand-in): as S11. -/
@[rust_fun
  "anchor_lang::{anchor_lang::AccountInfoData}::try_borrow_mut_lamports"]
def anchor_lang.AccountInfoData.try_borrow_mut_lamports (a : anchor_lang.AccountInfoData) :
    Result (anchor_lang.LamportsBorrow × (anchor_lang.LamportsBorrow → anchor_lang.AccountInfoData)) :=
  Aeneas.Std.Result.ok (⟨a.lamports⟩, fun b => { a with lamports := b.r })

/-- Gap S13b. `<LamportsBorrow as Try>::branch` (stand-in): always `Continue` with the balance;
    the write-back puts the (possibly updated) balance back. Same as the stand-in's Rust body. -/
@[rust_fun
  "anchor_lang::{core::ops::try_trait::Try<anchor_lang::LamportsBorrow<'a>>}::branch"]
def anchor_lang.LamportsBorrow.Insts.CoreOpsTry_traitTry.branch (b : anchor_lang.LamportsBorrow) :
    Result ((core.ops.control_flow.ControlFlow
      (core.result.Result Never anchor_lang.error.Error) anchor_lang.Lamports) ×
      (core.ops.control_flow.ControlFlow (core.result.Result Never anchor_lang.error.Error)
        anchor_lang.Lamports → anchor_lang.LamportsBorrow)) :=
  Aeneas.Std.Result.ok (core.ops.control_flow.ControlFlow.Continue b.r, fun cf =>
    match cf with
    | core.ops.control_flow.ControlFlow.Continue l => ⟨l⟩
    | core.ops.control_flow.ControlFlow.Break _ => b)

/-- Gap S14. `<Lamports as DerefMut>::deref_mut` (stand-in): the balance and its write-back. -/
@[rust_fun
  "anchor_lang::{core::ops::deref::DerefMut<anchor_lang::Lamports, u64>}::deref_mut"]
def anchor_lang.Lamports.Insts.CoreOpsDerefDerefMutU64.deref_mut
  (l : anchor_lang.Lamports) : Result (Std.U64 × (Std.U64 → anchor_lang.Lamports)) :=
  Aeneas.Std.Result.ok (l, fun v => v)

/-- Gap S15. `Rent::minimum_balance` — `opaque`: theorems hold for ANY rent-exempt minimum the
    runtime reports (the real formula uses floating point; it is not modelled). -/
@[rust_fun
  "anchor_lang::solana_program::rent::{anchor_lang::solana_program::rent::Rent}::minimum_balance"]
opaque anchor_lang.solana_program.rent.Rent.minimum_balance :
    anchor_lang.solana_program.rent.Rent → Std.Usize → Result Std.U64 :=
  fun _ _ => Aeneas.Std.Result.ok 0#u64

/-- Gap S16. `Rent::get()` (Sysvar) — `opaque`, as S2. -/
@[rust_fun
  "anchor_lang::solana_program::rent::{anchor_lang::solana_program::sysvar::Sysvar<anchor_lang::solana_program::rent::Rent>}::get"]
opaque anchor_lang.solana_program.rent.Rent.Insts.Anchor_langSolana_programSysvarSysvar.get :
    Result (core.result.Result anchor_lang.solana_program.rent.Rent anchor_lang.error.Error) :=
  Aeneas.Std.Result.ok (core.result.Result.Ok ⟨0#u64⟩)

/-- Gap S17. `Pubkey::default()` (derived `Default` on 32 bytes): the all-zero key. -/
@[rust_fun "anchor_lang::{core::default::Default<anchor_lang::Pubkey>}::default"]
def anchor_lang.Pubkey.Insts.CoreDefaultDefault.default : Result anchor_lang.Pubkey :=
  Aeneas.Std.Result.ok (Array.make 32#usize (List.replicate 32 0#u8))

/-- Gap S18. `Signer::to_account_info` (stand-in): the signer's `AccountInfo`. -/
@[rust_fun "anchor_lang::{anchor_lang::SignerData}::to_account_info"]
def anchor_lang.SignerData.to_account_info (s : anchor_lang.SignerData) :
    Result anchor_lang.AccountInfoData :=
  Aeneas.Std.Result.ok s.info

/-- Gap S19. `Account::to_account_info` (stand-in): the account's `AccountInfo`. As the real
    one, which clones the `&'info AccountInfo` the `Account` holds. -/
@[rust_fun "anchor_lang::{anchor_lang::Account<'info, @T>}::to_account_info"]
def anchor_lang.Account.to_account_info {T : Type _} (a : anchor_lang.Account T) :
    Result anchor_lang.AccountInfoData :=
  Aeneas.Std.Result.ok a.info

/-- Gap S20. `InterfaceAccount::to_account_info` (stand-in), as S19. -/
@[rust_fun "anchor_lang::{anchor_lang::InterfaceAccount<'info, @T>}::to_account_info"]
def anchor_lang.InterfaceAccount.to_account_info {T : Type _} (a : anchor_lang.InterfaceAccount T) :
    Result anchor_lang.AccountInfoData :=
  Aeneas.Std.Result.ok a.info

/-- Gap S21. `Interface::to_account_info` (stand-in), as S19. -/
@[rust_fun "anchor_lang::{anchor_lang::Interface<'info, @T>}::to_account_info"]
def anchor_lang.Interface.to_account_info {T : Type _} (a : anchor_lang.Interface T) :
    Result anchor_lang.AccountInfoData :=
  Aeneas.Std.Result.ok a.info

/-- Gap S22. `helpers::transfer::transfer_checked_with_hook` (LIVE file, byte-identical, but its
    body is NOT translated: `charon --opaque`). It builds a Token-2022 `transfer_checked`
    instruction and invokes it; what Token-2022 and the transfer hook then do is outside this
    model. `opaque`: theorems hold for ANY result of the call, and say nothing about token
    balances. -/
opaque helpers.transfer.transfer_checked_with_hook :
    anchor_lang.AccountInfoData → anchor_lang.AccountInfoData →
    anchor_lang.AccountInfoData → anchor_lang.AccountInfoData →
    anchor_lang.AccountInfoData → Slice anchor_lang.AccountInfoData →
    Std.U64 → Std.U8 → Slice (Slice (Slice Std.U8)) →
    Result (core.result.Result Unit anchor_lang.error.Error) :=
  fun _ _ _ _ _ _ _ _ _ => Aeneas.Std.Result.ok (core.result.Result.Ok ())

end fff_staking

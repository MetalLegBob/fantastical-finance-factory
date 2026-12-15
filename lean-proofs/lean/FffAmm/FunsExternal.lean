/- Hand-written fills for the items Aeneas leaves opaque in the AMM model. Each is listed in
   docs/gap-report.md (gaps A1-A33). A `def` is a TRUST ASSUMPTION that it matches the Rust it
   stands for (Rust `core`, or the stand-in's Rust body); an `opaque` adds no assumption: proofs
   cannot see its value, so every theorem holds for ANY result it returns. -/
module
public import Aeneas
public import FffAmm.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.style.setOption false
set_option linter.style.longLine false
open fff_amm
namespace fff_amm

/-! ## Rust `core` (same fills as the AMM/tax helper model `FffPure`, gaps 1-4) -/

/-- Gap A1. `<u64 as TryFrom<u128>>::try_from`: `Ok` when the value fits, else `Err`. Aeneas's
    own generic model. Rust: library/core/src/convert/num.rs. -/
@[rust_fun
  "core::convert::num::{core::convert::TryFrom<u64, u128, core::num::error::TryFromIntError>}::try_from"]
def U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from
  (i : Std.U128) : Result (core.result.Result Std.U64 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U64 i

/-- Gap A2. `RangeInclusive::contains` (via `RangeBounds::contains`, library/core/src/ops/range.rs):
    `start <= item && (if exhausted { item < end } else { item <= end })`, short-circuiting. -/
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

/-- Gap A3. `<Option<T> as Try>::branch`: `Some v` continues, `None` breaks. As FffPure gap 2. -/
@[rust_fun
  "core::option::{core::ops::try_trait::Try<core::option::Option<@T>>}::branch"]
def core.option.Option.Insts.CoreOpsTry_traitTry.branch
  {T : Type _} (o : Option T) : Result (core.ops.control_flow.ControlFlow (Option Never) T) :=
  match o with
  | some v => Aeneas.Std.Result.ok (.Continue v)
  | none => Aeneas.Std.Result.ok (.Break none)

/-- Gap A4. `<Option<T> as FromResidual<Option<!>>>::from_residual`: always `None`. As FffPure
    gap 3. -/
@[rust_fun
  "core::option::{core::ops::try_trait::FromResidual<core::option::Option<@T>, core::option::Option<!>>}::from_residual"]
def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
  (T : Type _) (r : Option Never) : Result (Option T) :=
  Aeneas.Std.Result.ok none

/-- Gap A5. `Result::ok`: `Ok x` → `Some x`, `Err _` → `None`. As FffPure gap 4. -/
@[rust_fun "core::result::{core::result::Result<@T, @E>}::ok"]
def core.result.Result.ok
  {T : Type _} {E : Type _} (r : core.result.Result T E) : Result (Option T) :=
  match r with
  | .Ok x => Aeneas.Std.Result.ok (some x)
  | .Err _ => Aeneas.Std.Result.ok none

/-! ## Keys -/

/-- Gap A6. `Pubkey == Pubkey` (derived `PartialEq` on 32 bytes): byte-wise equality. As staking
    gap S8. -/
@[rust_fun
  "anchor_lang::{core::cmp::PartialEq<anchor_lang::Pubkey, anchor_lang::Pubkey>}::eq"]
def anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq
  (a b : anchor_lang.Pubkey) : Result Bool :=
  Aeneas.Std.Result.ok (decide (a = b))

/-- Gap A7. `Pubkey < Pubkey` (derived `PartialOrd`; only `initialize_pool`'s canonical mint order
    check uses it). `opaque`: theorems hold for any ordering. -/
@[rust_fun
  "anchor_lang::{core::cmp::PartialOrd<anchor_lang::Pubkey, anchor_lang::Pubkey>}::partial_cmp"]
opaque anchor_lang.Pubkey.Insts.CoreCmpPartialOrdPubkey.partial_cmp :
    anchor_lang.Pubkey → anchor_lang.Pubkey → Result (Option Ordering) :=
  fun _ _ => Aeneas.Std.Result.ok none

/-- Gap A8. `Pubkey::to_bytes` (stand-in): the 32 bytes. Same as the stand-in's Rust body. -/
@[rust_fun "anchor_lang::{anchor_lang::Pubkey}::to_bytes"]
def anchor_lang.Pubkey.to_bytes (p : anchor_lang.Pubkey) : Result (Array Std.U8 32#usize) :=
  Aeneas.Std.Result.ok p

/-- The base58 alphabet. -/
def b58Alphabet : List Nat := "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".toList.map Char.toNat

/-- Gap A9. `__pubkey_from_str` (the stand-in's `pubkey!`): base58-decode the literal into 32
    big-endian bytes; panic on a non-base58 byte or a value above 32 bytes. Same as the stand-in's
    Rust body (and the real `pubkey!`, which decodes at compile time). -/
@[rust_fun "anchor_lang::__pubkey_from_str"]
def anchor_lang.__pubkey_from_str (s : Str) : Result anchor_lang.Pubkey :=
  match s.val.foldlM (fun n (c : Std.U8) => (b58Alphabet.idxOf? c.val).map (n * 58 + ·)) 0 with
  | none => Aeneas.Std.Result.fail .panic
  | some n =>
    if n < 2 ^ 256 then
      Aeneas.Std.Result.ok (Array.make 32#usize
        ((List.range 32).map (fun i => (⟨BitVec.ofNat _ ((n / 256 ^ (31 - i)) % 256)⟩ : Std.U8)))
        (by simp))
    else Aeneas.Std.Result.fail .panic

/-- Gap A10. The SPL Token program id `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`, decoded. -/
@[rust_const "anchor_spl::token::ID"]
def anchor_spl.token.ID : Result anchor_lang.Pubkey :=
  Aeneas.Std.Result.ok (Array.make 32#usize [6#u8, 221#u8, 246#u8, 225#u8, 215#u8, 101#u8, 161#u8,
    147#u8, 217#u8, 203#u8, 225#u8, 70#u8, 206#u8, 235#u8, 121#u8, 172#u8, 28#u8, 180#u8, 133#u8,
    237#u8, 95#u8, 91#u8, 55#u8, 145#u8, 58#u8, 140#u8, 245#u8, 133#u8, 126#u8, 255#u8, 0#u8, 169#u8])

/-- Gap A11. The Token-2022 program id `TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb`, decoded. -/
@[rust_const "anchor_spl::token_2022::ID"]
def anchor_spl.token_2022.ID : Result anchor_lang.Pubkey :=
  Aeneas.Std.Result.ok (Array.make 32#usize [6#u8, 221#u8, 246#u8, 225#u8, 238#u8, 117#u8, 143#u8,
    222#u8, 24#u8, 66#u8, 93#u8, 188#u8, 228#u8, 108#u8, 205#u8, 218#u8, 182#u8, 26#u8, 252#u8,
    77#u8, 131#u8, 185#u8, 13#u8, 39#u8, 254#u8, 189#u8, 249#u8, 40#u8, 216#u8, 161#u8, 139#u8, 252#u8])

/-! ## Sysvars and account plumbing (stand-in bodies) -/

/-- Gap A12. `Clock::get()` — `opaque`, as staking gap S2. -/
@[rust_fun "anchor_lang::{anchor_lang::Clock}::get"]
opaque anchor_lang.Clock.get : Result (core.result.Result anchor_lang.Clock anchor_lang.error.Error) :=
  Aeneas.Std.Result.ok (core.result.Result.Ok ⟨0#u64, 0#i64⟩)

/-- Gap A13. `Signer::key` (stand-in): the signer's key. -/
@[rust_fun "anchor_lang::{anchor_lang::SignerData}::key"]
def anchor_lang.SignerData.key (s : anchor_lang.SignerData) : Result anchor_lang.Pubkey :=
  Aeneas.Std.Result.ok s.info.key

/-- Gap A14. `Signer::to_account_info` (stand-in): the signer's `AccountInfo`. -/
@[rust_fun "anchor_lang::{anchor_lang::SignerData}::to_account_info"]
def anchor_lang.SignerData.to_account_info (s : anchor_lang.SignerData) :
    Result anchor_lang.AccountInfoData :=
  Aeneas.Std.Result.ok s.info

/-- Gap A15. `AccountInfo::key` (stand-in). -/
@[rust_fun "anchor_lang::{anchor_lang::AccountInfoData}::key"]
def anchor_lang.AccountInfoData.impl.key (a : anchor_lang.AccountInfoData) : Result anchor_lang.Pubkey :=
  Aeneas.Std.Result.ok a.key

/-- Gap A16. `AccountInfo::try_borrow_data` — `opaque`: any account data, or an error. -/
@[rust_fun "anchor_lang::{anchor_lang::AccountInfoData}::try_borrow_data"]
opaque anchor_lang.AccountInfoData.try_borrow_data :
    anchor_lang.AccountInfoData → Result anchor_lang.DataBorrow :=
  fun _ => Aeneas.Std.Result.ok ⟨alloc.vec.Vec.new Std.U8⟩

/-- Gap A17. `AccountInfo::owner == &id` (stand-in `OwnerRef`): byte-wise equality of the owner
    and the key. Same as the stand-in's Rust body. -/
@[rust_fun
  "anchor_lang::{core::cmp::PartialEq<anchor_lang::OwnerRef, &'a anchor_lang::Pubkey>}::eq"]
def anchor_lang.OwnerRef.Insts.CoreCmpPartialEqSharedAPubkey.eq
  (o : anchor_lang.OwnerRef) (k : anchor_lang.Pubkey) : Result Bool :=
  Aeneas.Std.Result.ok (decide (o = k))

/-- Gap A18. `<DataBorrow as Try>::branch` (stand-in): always `Continue` with the data. -/
@[rust_fun
  "anchor_lang::{core::ops::try_trait::Try<anchor_lang::DataBorrow>}::branch"]
def anchor_lang.DataBorrow.Insts.CoreOpsTry_traitTry.branch (d : anchor_lang.DataBorrow) :
    Result (core.ops.control_flow.ControlFlow
      (core.result.Result Never anchor_lang.error.Error) (alloc.vec.Vec Std.U8)) :=
  Aeneas.Std.Result.ok (core.ops.control_flow.ControlFlow.Continue d.r)

/-- Gap A19. `AccountDeserialize::try_deserialize` (the ArbConfig read) — `opaque`: any
    deserialised config, or an error. -/
@[rust_fun
  "anchor_lang::accounts_regionfree::{anchor_lang::accounts_regionfree::AccountDeserialize<@T>}::try_deserialize"]
opaque anchor_lang.accounts_regionfree.AccountDeserialize.Blanket.try_deserialize
  (T : Type _) : Slice Std.U8 → Result ((core.result.Result T anchor_lang.error.Error) × (Slice Std.U8)) :=
  fun s => Aeneas.Std.Result.ok (core.result.Result.Err (), s)

/-- Gap A20. `Account::to_account_info` (stand-in): the account's `AccountInfo`. As S19. -/
@[rust_fun
  "anchor_lang::accounts_regionfree::{anchor_lang::accounts_regionfree::Account<'info, @T>}::to_account_info"]
def anchor_lang.accounts_regionfree.Account.to_account_info {T : Type _}
    (a : anchor_lang.accounts_regionfree.Account T) : Result anchor_lang.AccountInfoData :=
  Aeneas.Std.Result.ok a.info

/-- Gap A21. `Account::key` (stand-in): the account's key. -/
@[rust_fun
  "anchor_lang::accounts_regionfree::{anchor_lang::accounts_regionfree::Account<'info, @T>}::key"]
def anchor_lang.accounts_regionfree.Account.key {T : Type _}
    (a : anchor_lang.accounts_regionfree.Account T) : Result anchor_lang.Pubkey :=
  Aeneas.Std.Result.ok a.info.key

/-- Gap A22. `Account::exit` (serialise the data back) — `opaque`: it may fail; it changes nothing
    the model tracks. -/
@[rust_fun
  "anchor_lang::accounts_regionfree::{anchor_lang::accounts_regionfree::Account<'info, @T>}::exit"]
opaque anchor_lang.accounts_regionfree.Account.exit {T : Type _} {P : Type _} :
    anchor_lang.accounts_regionfree.Account T → P → Result
      (core.result.Result Unit anchor_lang.error.Error) :=
  fun _ _ => Aeneas.Std.Result.ok (core.result.Result.Ok ())

/-- Gap A23. `Interface::to_account_info` (stand-in). As S21. -/
@[rust_fun
  "anchor_lang::accounts_regionfree::{anchor_lang::accounts_regionfree::InterfaceData<@T>}::to_account_info"]
def anchor_lang.accounts_regionfree.InterfaceData.to_account_info {T : Type _}
    (a : anchor_lang.accounts_regionfree.InterfaceData T) : Result anchor_lang.AccountInfoData :=
  Aeneas.Std.Result.ok a.info

/-- Gap A24. `Interface::key()` (stand-in): the key in its `AccountInfo`. -/
@[rust_fun
  "anchor_lang::accounts_regionfree::{anchor_lang::accounts_regionfree::InterfaceData<@T>}::key"]
def anchor_lang.accounts_regionfree.InterfaceData.impl.key {T : Type _}
    (a : anchor_lang.accounts_regionfree.InterfaceData T) : Result anchor_lang.Pubkey :=
  Aeneas.Std.Result.ok a.info.key

/-- Gap A25. `<Account<T> as Deref>::deref` (stand-in): the account data. As S3. -/
@[rust_fun
  "anchor_lang::accounts_regionfree::{core::ops::deref::Deref<anchor_lang::accounts_regionfree::Account<'info, @T>, @T>}::deref"]
def anchor_lang.accounts_regionfree.Account.Insts.CoreOpsDerefDeref.deref {T : Type _}
    (a : anchor_lang.accounts_regionfree.Account T) : Result T :=
  Aeneas.Std.Result.ok a.data

/-- Gap A26. `<Account<T> as DerefMut>::deref_mut` (stand-in): the data and its write-back. As S4. -/
@[rust_fun
  "anchor_lang::accounts_regionfree::{core::ops::deref::DerefMut<anchor_lang::accounts_regionfree::Account<'info, @T>, @T>}::deref_mut"]
def anchor_lang.accounts_regionfree.Account.Insts.CoreOpsDerefDerefMut.deref_mut {T : Type _}
    (a : anchor_lang.accounts_regionfree.Account T) :
    Result (T × (T → anchor_lang.accounts_regionfree.Account T)) :=
  Aeneas.Std.Result.ok (a.data, fun d => { a with data := d })

/-- Gap A27. `InterfaceAccount<Mint>::to_account_info` (stand-in). -/
@[rust_fun
  "anchor_spl::token_interface::{anchor_spl::token_interface::MintAccount}::to_account_info"]
def anchor_spl.token_interface.MintAccount.to_account_info
    (a : anchor_spl.token_interface.MintAccount) : Result anchor_lang.AccountInfoData :=
  Aeneas.Std.Result.ok a.info

/-- Gap A28. `InterfaceAccount<Mint>::key` (stand-in). -/
@[rust_fun
  "anchor_spl::token_interface::{anchor_spl::token_interface::MintAccount}::key"]
def anchor_spl.token_interface.MintAccount.key
    (a : anchor_spl.token_interface.MintAccount) : Result anchor_lang.Pubkey :=
  Aeneas.Std.Result.ok a.info.key

/-- Gap A29. `InterfaceAccount<TokenAccount>::to_account_info` (stand-in). -/
@[rust_fun
  "anchor_spl::token_interface::{anchor_spl::token_interface::TokenAccountAccount}::to_account_info"]
def anchor_spl.token_interface.TokenAccountAccount.to_account_info
    (a : anchor_spl.token_interface.TokenAccountAccount) : Result anchor_lang.AccountInfoData :=
  Aeneas.Std.Result.ok a.info

/-- Gap A30. `InterfaceAccount<TokenAccount>::key` (stand-in). -/
@[rust_fun
  "anchor_spl::token_interface::{anchor_spl::token_interface::TokenAccountAccount}::key"]
def anchor_spl.token_interface.TokenAccountAccount.key
    (a : anchor_spl.token_interface.TokenAccountAccount) : Result anchor_lang.Pubkey :=
  Aeneas.Std.Result.ok a.info.key

/-! ## Live helpers left untranslated (`charon --opaque`) -/

/-- Gap A31. `helpers::mint_policy::validate_amount_preserving_mint` (LIVE, byte-identical, body
    not translated: it parses Token-2022 extension data). `opaque`: any result. -/
opaque helpers.mint_policy.validate_amount_preserving_mint :
    anchor_lang.AccountInfoData → Result (core.result.Result Unit
      helpers.mint_policy.MintPolicyViolation) :=
  fun _ => Aeneas.Std.Result.ok (core.result.Result.Ok ())

/-- Gap A32. `helpers::transfers::transfer_t22_checked` (LIVE, body not translated: builds and
    invokes a Token-2022 `transfer_checked` CPI). `opaque`: any result; nothing about token
    balances. -/
opaque helpers.transfers.transfer_t22_checked :
    anchor_lang.AccountInfoData → anchor_lang.AccountInfoData →
    anchor_lang.AccountInfoData → anchor_lang.AccountInfoData →
    anchor_lang.AccountInfoData → Std.U64 → Std.U8 → Slice (Slice (Slice Std.U8)) →
    Slice anchor_lang.AccountInfoData → Result (core.result.Result Unit anchor_lang.error.Error) :=
  fun _ _ _ _ _ _ _ _ _ => Aeneas.Std.Result.ok (core.result.Result.Ok ())

/-- Gap A33. `helpers::transfers::transfer_spl` (LIVE, body not translated: an SPL Token
    `transfer_checked` CPI). `opaque`, as A32. -/
opaque helpers.transfers.transfer_spl :
    anchor_lang.AccountInfoData → anchor_lang.AccountInfoData →
    anchor_lang.AccountInfoData → anchor_lang.AccountInfoData →
    anchor_lang.AccountInfoData → Std.U64 → Std.U8 → Slice (Slice (Slice Std.U8)) →
    Result (core.result.Result Unit anchor_lang.error.Error) :=
  fun _ _ _ _ _ _ _ _ => Aeneas.Std.Result.ok (core.result.Result.Ok ())

end fff_amm

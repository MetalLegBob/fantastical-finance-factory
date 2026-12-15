/- Hand-written fills for the items Aeneas leaves opaque in the transfer-hook model. Each is
   listed in docs/batch-vaulthook.md (gaps H1-H22). A `def` is a TRUST ASSUMPTION that it matches
   the Rust it stands for (Rust `core`, or the stand-in's Rust body); an `opaque` adds no
   assumption: proofs cannot see its value, so every theorem holds for ANY result it returns. -/
module
public import Aeneas
public import FffHook.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.style.setOption false
set_option linter.style.longLine false
open fff_hook
namespace fff_hook

/-- Gap H1. `Option<T> == Option<T>` (derived `PartialEq`, library/core/src/option.rs): both
    `None`, or both `Some` with equal contents. -/
@[rust_fun
  "core::option::{core::cmp::PartialEq<core::option::Option<@T>, core::option::Option<@T>>}::eq"]
def core.option.Option.Insts.CoreCmpPartialEqOption.eq
  {T : Type _} (inst : core.cmp.PartialEq T T) : Option T → Option T → Result Bool
  | none, none => ok true
  | some a, some b => inst.eq a b
  | _, _ => ok false

/-- Gap H2. `Pubkey == Pubkey` (derived `PartialEq` on 32 bytes). As vault gap V2. -/
@[rust_fun
  "anchor_lang::{core::cmp::PartialEq<anchor_lang::Pubkey, anchor_lang::Pubkey>}::eq"]
def anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq
  (a b : anchor_lang.Pubkey) : Result Bool :=
  ok (decide (a = b))

/-- Gap H3. `Pubkey::default()` (derived `Default`): 32 zero bytes. -/
@[rust_fun "anchor_lang::{core::default::Default<anchor_lang::Pubkey>}::default"]
def anchor_lang.Pubkey.Insts.CoreDefaultDefault.default : Result anchor_lang.Pubkey :=
  ok (Array.make 32#usize (List.replicate 32 0#u8) (by simp))

/-- Gap H4. `Pubkey::find_program_address` — `opaque`: the PDA derivation (sha256 and the
    off-curve search). Theorems hold for any result; where they need it, PDA uniqueness is a named
    assumption (PDA, HookTheorems.lean). -/
@[rust_fun "anchor_lang::{anchor_lang::Pubkey}::find_program_address"]
opaque anchor_lang.Pubkey.find_program_address :
    Slice (Slice Std.U8) → anchor_lang.Pubkey → Result (anchor_lang.Pubkey × Std.U8) :=
  fun _ p => ok (p, 0#u8)

/-- Gap H5. `<Pubkey as AsRef<[u8]>>::as_ref` (stand-in): the 32 bytes. -/
@[rust_fun "anchor_lang::{core::convert::AsRef<anchor_lang::Pubkey, [u8]>}::as_ref"]
def anchor_lang.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref (p : anchor_lang.Pubkey) :
    Result (Slice Std.U8) :=
  ok (Array.to_slice p)

/-- Gap H6. The System program id: 32 zero bytes (`11111111111111111111111111111111`). -/
@[rust_const "anchor_lang::system_program::ID"]
def anchor_lang.system_program.ID : Result anchor_lang.Pubkey :=
  ok (Array.make 32#usize (List.replicate 32 0#u8) (by simp))

/-- The base58 alphabet. -/
def b58Alphabet : List Nat := "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".toList.map Char.toNat

/-- Base58 decode into 32 big-endian bytes (`none` where the Rust panics). As vault `b58DecodeL`
    and AMM gap A9. -/
def b58DecodeL (l : List Std.U8) : Option anchor_lang.Pubkey :=
  match l.foldlM (fun n (c : Std.U8) => (b58Alphabet.idxOf? c.val).map (n * 58 + ·)) 0 with
  | none => none
  | some n =>
    if n < 2 ^ 256 then
      some (Array.make 32#usize
        ((List.range 32).map (fun i => (⟨BitVec.ofNat _ ((n / 256 ^ (31 - i)) % 256)⟩ : Std.U8)))
        (by simp))
    else none

/-- Gap H7. `__pubkey_from_str` (the stand-in's `pubkey!`, used by the program `ID`): base58
    decode; panic on bad input. As AMM gap A9. -/
@[rust_fun "anchor_lang::__pubkey_from_str"]
def anchor_lang.__pubkey_from_str (s : Str) : Result anchor_lang.Pubkey :=
  match b58DecodeL s.val with
  | some p => ok p
  | none => fail .panic

/-- Gap H8. `Clock::get()` — `opaque`, as staking gap S2. -/
@[rust_fun "anchor_lang::{anchor_lang::Clock}::get"]
opaque anchor_lang.Clock.get : Result (core.result.Result anchor_lang.Clock anchor_lang.error.Error) :=
  ok (core.result.Result.Ok ⟨0#u64, 0#i64⟩)

/-- Gap H9. `Signer::key` (stand-in). -/
@[rust_fun "anchor_lang::{anchor_lang::SignerData}::key"]
def anchor_lang.SignerData.key (s : anchor_lang.SignerData) : Result anchor_lang.Pubkey :=
  ok s.info.key

/-- Gap H10. `AccountInfo::key` (stand-in). -/
@[rust_fun "anchor_lang::{anchor_lang::AccountInfoData}::key"]
def anchor_lang.AccountInfoData.impl.key (a : anchor_lang.AccountInfoData) : Result anchor_lang.Pubkey :=
  ok a.key

/-- Gap H11. `AccountInfo::data_is_empty` — `opaque`: any answer, as a fixed function of the
    account (the stand-in carries no data bytes). -/
@[rust_fun "anchor_lang::{anchor_lang::AccountInfoData}::data_is_empty"]
opaque anchor_lang.AccountInfoData.data_is_empty : anchor_lang.AccountInfoData → Result Bool :=
  fun _ => ok true

/-- Gap H12. `info.owner == &id` (stand-in): key equality. -/
@[rust_fun
  "anchor_lang::{core::cmp::PartialEq<anchor_lang::OwnerRef, &'a anchor_lang::Pubkey>}::eq"]
def anchor_lang.OwnerRef.Insts.CoreCmpPartialEqSharedAPubkey.eq
  (o : anchor_lang.OwnerRef) (k : anchor_lang.Pubkey) : Result Bool :=
  ok (decide (o = k))

/-- Gap H13. `Account` deref (stand-in): the data. -/
@[rust_fun
  "anchor_lang::accounts_regionfree::{core::ops::deref::Deref<anchor_lang::accounts_regionfree::Account<'info, @T>, @T>}::deref"]
def anchor_lang.accounts_regionfree.Account.Insts.CoreOpsDerefDeref.deref {T : Type _}
    (a : anchor_lang.accounts_regionfree.Account T) : Result T :=
  ok a.data

/-- Gap H14. `Account` deref_mut (stand-in): the data, and write-back. -/
@[rust_fun
  "anchor_lang::accounts_regionfree::{core::ops::deref::DerefMut<anchor_lang::accounts_regionfree::Account<'info, @T>, @T>}::deref_mut"]
def anchor_lang.accounts_regionfree.Account.Insts.CoreOpsDerefDerefMut.deref_mut {T : Type _}
    (a : anchor_lang.accounts_regionfree.Account T) :
    Result (T × (T → anchor_lang.accounts_regionfree.Account T)) :=
  ok (a.data, fun d => { a with data := d })

/-- Gap H15. `UncheckedAccount::to_account_info` (stand-in). -/
@[rust_fun "anchor_lang::{anchor_lang::UncheckedAccount<'info>}::to_account_info"]
def anchor_lang.UncheckedAccount.to_account_info (a : anchor_lang.UncheckedAccount) :
    Result anchor_lang.AccountInfoData :=
  ok a.info

/-- Gap H16. `UncheckedAccount::key` (stand-in). -/
@[rust_fun "anchor_lang::{anchor_lang::UncheckedAccount<'info>}::key"]
def anchor_lang.UncheckedAccount.key (a : anchor_lang.UncheckedAccount) :
    Result anchor_lang.Pubkey :=
  ok a.info.key

/-- Gap H17. `InterfaceAccount<Mint>::to_account_info` (stand-in). -/
@[rust_fun
  "anchor_spl::token_interface::{anchor_spl::token_interface::MintAccount}::to_account_info"]
def anchor_spl.token_interface.MintAccount.to_account_info
    (a : anchor_spl.token_interface.MintAccount) : Result anchor_lang.AccountInfoData :=
  ok a.info

/-- Gap H18. `InterfaceAccount<TokenAccount>::to_account_info` (stand-in). -/
@[rust_fun
  "anchor_spl::token_interface::{anchor_spl::token_interface::TokenAccountAccount}::to_account_info"]
def anchor_spl.token_interface.TokenAccountAccount.to_account_info
    (a : anchor_spl.token_interface.TokenAccountAccount) : Result anchor_lang.AccountInfoData :=
  ok a.info

/-- Gap H19. `InterfaceAccount<TokenAccount>::key` (stand-in). -/
@[rust_fun
  "anchor_spl::token_interface::{anchor_spl::token_interface::TokenAccountAccount}::key"]
def anchor_spl.token_interface.TokenAccountAccount.key
    (a : anchor_spl.token_interface.TokenAccountAccount) : Result anchor_lang.Pubkey :=
  ok a.info.key

/-- Gap H20. `spl_token_2022::id()`: the Token-2022 program id
    `TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb`, decoded (same bytes as AMM gap A11). -/
@[rust_fun "spl_token_2022::id"]
def spl_token_2022.id : Result anchor_lang.Pubkey :=
  ok (Array.make 32#usize [6#u8, 221#u8, 246#u8, 225#u8, 238#u8, 117#u8, 143#u8,
    222#u8, 24#u8, 66#u8, 93#u8, 188#u8, 228#u8, 108#u8, 205#u8, 218#u8, 182#u8, 26#u8, 252#u8,
    77#u8, 131#u8, 185#u8, 13#u8, 39#u8, 254#u8, 189#u8, 249#u8, 40#u8, 216#u8, 161#u8, 139#u8, 252#u8])

/-- Gap H21. `check_is_transferring` (LIVE, byte-identical, body not translated: it parses the
    source account's Token-2022 extension data and requires its `TransferHookAccount.transferring`
    flag, which Token-2022 sets only while it executes a transfer of that account). `opaque`: any
    result. -/
opaque instructions.transfer_hook.check_is_transferring :
    anchor_lang.AccountInfoData → Result (core.result.Result Unit anchor_lang.error.Error) :=
  fun _ => ok (core.result.Result.Ok ())

end fff_hook

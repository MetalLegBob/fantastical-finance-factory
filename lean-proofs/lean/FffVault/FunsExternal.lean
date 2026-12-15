/- Hand-written fills for the items Aeneas leaves opaque in the conversion-vault model. Each is
   listed in docs/batch-vaulthook.md (gaps V1-V13). A `def` is a TRUST ASSUMPTION that it matches
   the Rust it stands for (Rust `core`, or the stand-in's Rust body); an `opaque` adds no
   assumption: proofs cannot see its value, so every theorem holds for ANY result it returns. -/
module
public import Aeneas
public import FffVault.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.style.setOption false
set_option linter.style.longLine false
open fff_vault
namespace fff_vault

/-- Gap V1. `Option::ok_or_else` (library/core/src/option.rs): `Some v` → `Ok v`; `None` → call
    the closure once and return `Err` of its result. -/
@[rust_fun "core::option::{core::option::Option<@T>}::ok_or_else"]
def core.option.Option.ok_or_else
  {T : Type _} {E : Type _} {F : Type _} (inst : core.ops.function.FnOnce F Unit E) :
  Option T → F → Result (core.result.Result T E)
  | some v, _ => ok (core.result.Result.Ok v)
  | none, f => do let e ← inst.call_once f (); ok (core.result.Result.Err e)

/-- Gap V2. `Pubkey == Pubkey` (derived `PartialEq` on 32 bytes): byte-wise equality. As AMM gap
    A6 / staking gap S8. -/
@[rust_fun
  "anchor_lang::{core::cmp::PartialEq<anchor_lang::Pubkey, anchor_lang::Pubkey>}::eq"]
def anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq
  (a b : anchor_lang.Pubkey) : Result Bool :=
  ok (decide (a = b))

/-- The base58 alphabet. -/
def b58Alphabet : List Nat := "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".toList.map Char.toNat

/-- The stand-in's `__pubkey_from_str` (as AMM gap A9): base58-decode into 32 big-endian bytes;
    `none` on a non-base58 byte or a value above 32 bytes (the Rust panics there). -/
def b58DecodeL (l : List Std.U8) : Option anchor_lang.Pubkey :=
  match l.foldlM (fun n (c : Std.U8) => (b58Alphabet.idxOf? c.val).map (n * 58 + ·)) 0 with
  | none => none
  | some n =>
    if n < 2 ^ 256 then
      some (Array.make 32#usize
        ((List.range 32).map (fun i => (⟨BitVec.ofNat _ ((n / 256 ^ (31 - i)) % 256)⟩ : Std.U8)))
        (by simp))
    else none

/-- `b58DecodeL` on the string's bytes. -/
def b58Decode (s : Str) : Option anchor_lang.Pubkey := b58DecodeL s.val

/-- Gap V3. `<Pubkey as FromStr>::from_str` (stand-in body: `Ok(__pubkey_from_str(s))`, which
    panics on bad input): base58 decode. The live constants call it on the three mint addresses. -/
@[rust_fun
  "anchor_lang::{core::str::traits::FromStr<anchor_lang::Pubkey, ()>}::from_str"]
def anchor_lang.Pubkey.Insts.CoreStrTraitsFromStrTuple.from_str
  (s : Str) : Result (core.result.Result anchor_lang.Pubkey Unit) :=
  match b58Decode s with
  | some p => ok (core.result.Result.Ok p)
  | none => fail .panic

/-- Gap V4. `Signer::key` (stand-in): the signer's key. -/
@[rust_fun "anchor_lang::{anchor_lang::SignerData}::key"]
def anchor_lang.SignerData.key (s : anchor_lang.SignerData) : Result anchor_lang.Pubkey :=
  ok s.info.key

/-- Gap V5. `Signer::to_account_info` (stand-in): the signer's `AccountInfo`. -/
@[rust_fun "anchor_lang::{anchor_lang::SignerData}::to_account_info"]
def anchor_lang.SignerData.to_account_info (s : anchor_lang.SignerData) :
    Result anchor_lang.AccountInfoData :=
  ok s.info

/-- Gap V6. `Account::to_account_info` (stand-in). -/
@[rust_fun
  "anchor_lang::accounts_regionfree::{anchor_lang::accounts_regionfree::Account<'info, @T>}::to_account_info"]
def anchor_lang.accounts_regionfree.Account.to_account_info {T : Type _}
    (a : anchor_lang.accounts_regionfree.Account T) : Result anchor_lang.AccountInfoData :=
  ok a.info

/-- Gap V7. `Interface::to_account_info` (stand-in). -/
@[rust_fun
  "anchor_lang::accounts_regionfree::{anchor_lang::accounts_regionfree::InterfaceData<@T>}::to_account_info"]
def anchor_lang.accounts_regionfree.InterfaceData.to_account_info {T : Type _}
    (a : anchor_lang.accounts_regionfree.InterfaceData T) : Result anchor_lang.AccountInfoData :=
  ok a.info

/-- Gap V8. `Account` deref (stand-in): the data. -/
@[rust_fun
  "anchor_lang::accounts_regionfree::{core::ops::deref::Deref<anchor_lang::accounts_regionfree::Account<'info, @T>, @T>}::deref"]
def anchor_lang.accounts_regionfree.Account.Insts.CoreOpsDerefDeref.deref {T : Type _}
    (a : anchor_lang.accounts_regionfree.Account T) : Result T :=
  ok a.data

/-- Gap V9. `Account` deref_mut (stand-in): the data, and write-back. -/
@[rust_fun
  "anchor_lang::accounts_regionfree::{core::ops::deref::DerefMut<anchor_lang::accounts_regionfree::Account<'info, @T>, @T>}::deref_mut"]
def anchor_lang.accounts_regionfree.Account.Insts.CoreOpsDerefDerefMut.deref_mut {T : Type _}
    (a : anchor_lang.accounts_regionfree.Account T) :
    Result (T × (T → anchor_lang.accounts_regionfree.Account T)) :=
  ok (a.data, fun d => { a with data := d })

/-- Gap V10. `InterfaceAccount<Mint>::to_account_info` (stand-in). -/
@[rust_fun
  "anchor_spl::token_interface::{anchor_spl::token_interface::MintAccount}::to_account_info"]
def anchor_spl.token_interface.MintAccount.to_account_info
    (a : anchor_spl.token_interface.MintAccount) : Result anchor_lang.AccountInfoData :=
  ok a.info

/-- Gap V11. `InterfaceAccount<Mint>::key` (stand-in). -/
@[rust_fun
  "anchor_spl::token_interface::{anchor_spl::token_interface::MintAccount}::key"]
def anchor_spl.token_interface.MintAccount.key
    (a : anchor_spl.token_interface.MintAccount) : Result anchor_lang.Pubkey :=
  ok a.info.key

/-- Gap V12. `InterfaceAccount<TokenAccount>::to_account_info` (stand-in). -/
@[rust_fun
  "anchor_spl::token_interface::{anchor_spl::token_interface::TokenAccountAccount}::to_account_info"]
def anchor_spl.token_interface.TokenAccountAccount.to_account_info
    (a : anchor_spl.token_interface.TokenAccountAccount) : Result anchor_lang.AccountInfoData :=
  ok a.info

/-- Gap V13. `helpers::hook_helper::transfer_t22_checked` (LIVE, byte-identical, body not
    translated: it checks the token program id and `amount > 0`, then builds and invokes a
    Token-2022 `transfer_checked` CPI). `opaque`: any result; nothing about token balances. Token
    movement is the named assumption T22V (VaultTokens.lean), which includes the assumption that
    this helper wires its arguments through to the CPI correctly (Aeneas cannot translate its
    loops, so that is not proven). -/
opaque helpers.hook_helper.transfer_t22_checked :
    anchor_lang.AccountInfoData → anchor_lang.AccountInfoData →
    anchor_lang.AccountInfoData → anchor_lang.AccountInfoData →
    anchor_lang.AccountInfoData → Std.U64 → Std.U8 → Slice (Slice (Slice Std.U8)) →
    Slice anchor_lang.AccountInfoData → Result (core.result.Result Unit anchor_lang.error.Error) :=
  fun _ _ _ _ _ _ _ _ _ => ok (core.result.Result.Ok ())

end fff_vault

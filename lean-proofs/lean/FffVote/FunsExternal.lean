/- Hand-written fills for the items Aeneas leaves opaque in the Vote model. Each is listed in
   docs/batch-vote.md (gaps V1-V11). A `def` is a TRUST ASSUMPTION that it matches the Rust it
   stands for (Rust `core`, or the stand-in's Rust body); an `opaque` adds no assumption: proofs
   cannot see its value, so every theorem holds for ANY result it returns. Most fills are the
   same as the AMM model's (gap number noted). -/
module
public import Aeneas
public import FffVote.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.style.setOption false
set_option linter.style.longLine false
open fff_vote
namespace fff_vote

/-- Elementwise equality of two lists under a `PartialEq` instance (short-circuits on the first
    `false`, as Rust's slice equality does). -/
def listEqM {T U : Type _} (inst : core.cmp.PartialEq T U) : List T → List U → Result Bool
  | [], [] => ok true
  | x :: xs, y :: ys => do
    let b ← inst.eq x y
    if b then listEqM inst xs ys else ok false
  | _, _ => ok false

/-- Gap V1. `<[T] as PartialEq<[U; N]>>::eq` (library/core/src/array/equality.rs): `false` unless
    the slice has length N, then elementwise `==`. -/
@[rust_fun "core::array::equality::{core::cmp::PartialEq<[@T], [@U; @N]>}::eq"]
def Slice.Insts.CoreCmpPartialEqArray.eq
  {T : Type _} {U : Type _} {N : Std.Usize} (cmpPartialEqInst : core.cmp.PartialEq T U)
  (s : Slice T) (a : Array U N) : Result Bool :=
  if s.length = N.val then listEqM cmpPartialEqInst s.val a.val else ok false

/-- Gap V2. `AccountInfo::try_borrow_data` (stand-in, feature `vote`): the account's data bytes.
    The real call returns a `Ref` to the data; it fails only if the data is already mutably
    borrowed, which never happens in these handlers (no other borrow is live). -/
@[rust_fun "anchor_lang::{anchor_lang::AccountInfoData}::try_borrow_data"]
def anchor_lang.AccountInfoData.try_borrow_data (a : anchor_lang.AccountInfoData) :
    Result anchor_lang.DataBorrow :=
  ok ⟨a.data⟩

/-- Gap V3 (as AMM A8). `Pubkey::to_bytes` (stand-in): the 32 bytes. Same as the stand-in's Rust body. -/
@[rust_fun "anchor_lang::{anchor_lang::Pubkey}::to_bytes"]
def anchor_lang.Pubkey.to_bytes (p : anchor_lang.Pubkey) : Result (Array Std.U8 32#usize) :=
  Aeneas.Std.Result.ok p

/-- The base58 alphabet. -/
def b58Alphabet : List Nat := "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".toList.map Char.toNat

/-- Gap V4 (as AMM A9). `__pubkey_from_str` (the stand-in's `pubkey!`): base58-decode the literal into 32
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

/-- Gap V5 (as AMM A12). `Clock::get()` — `opaque`, as staking gap S2. -/
@[rust_fun "anchor_lang::{anchor_lang::Clock}::get"]
opaque anchor_lang.Clock.get : Result (core.result.Result anchor_lang.Clock anchor_lang.error.Error) :=
  Aeneas.Std.Result.ok (core.result.Result.Ok ⟨0#u64, 0#i64⟩)

/-- Gap V6 (as AMM A13). `Signer::key` (stand-in): the signer's key. -/
@[rust_fun "anchor_lang::{anchor_lang::SignerData}::key"]
def anchor_lang.SignerData.key (s : anchor_lang.SignerData) : Result anchor_lang.Pubkey :=
  Aeneas.Std.Result.ok s.info.key

/-- Gap V7 (as AMM A17). `AccountInfo::owner == &id` (stand-in `OwnerRef`): byte-wise equality of the owner
    and the key. Same as the stand-in's Rust body. -/
@[rust_fun
  "anchor_lang::{core::cmp::PartialEq<anchor_lang::OwnerRef, &'a anchor_lang::Pubkey>}::eq"]
def anchor_lang.OwnerRef.Insts.CoreCmpPartialEqSharedAPubkey.eq
  (o : anchor_lang.OwnerRef) (k : anchor_lang.Pubkey) : Result Bool :=
  Aeneas.Std.Result.ok (decide (o = k))

/-- Gap V8 (as AMM A18). `<DataBorrow as Try>::branch` (stand-in): always `Continue` with the data. -/
@[rust_fun
  "anchor_lang::{core::ops::try_trait::Try<anchor_lang::DataBorrow>}::branch"]
def anchor_lang.DataBorrow.Insts.CoreOpsTry_traitTry.branch (d : anchor_lang.DataBorrow) :
    Result (core.ops.control_flow.ControlFlow
      (core.result.Result Never anchor_lang.error.Error) (alloc.vec.Vec Std.U8)) :=
  Aeneas.Std.Result.ok (core.ops.control_flow.ControlFlow.Continue d.r)

/-- Gap V9 (as AMM A19). `AccountDeserialize::try_deserialize` (finalize_week's Tally read) —
    `opaque`: any deserialised value, or an error. The link to the stored tally is the named
    assumption DESER (docs/batch-vote.md). -/
@[rust_fun
  "anchor_lang::accounts_regionfree::{anchor_lang::accounts_regionfree::AccountDeserialize<@T>}::try_deserialize"]
opaque anchor_lang.accounts_regionfree.AccountDeserialize.Blanket.try_deserialize
  (T : Type _) : Slice Std.U8 → Result ((core.result.Result T anchor_lang.error.Error) × (Slice Std.U8)) :=
  fun s => Aeneas.Std.Result.ok (core.result.Result.Err (), s)

/-- Gap V10 (as AMM A25). `<Account<T> as Deref>::deref` (stand-in): the account data. As S3. -/
@[rust_fun
  "anchor_lang::accounts_regionfree::{core::ops::deref::Deref<anchor_lang::accounts_regionfree::Account<'info, @T>, @T>}::deref"]
def anchor_lang.accounts_regionfree.Account.Insts.CoreOpsDerefDeref.deref {T : Type _}
    (a : anchor_lang.accounts_regionfree.Account T) : Result T :=
  Aeneas.Std.Result.ok a.data

/-- Gap V11 (as AMM A26). `<Account<T> as DerefMut>::deref_mut` (stand-in): the data and its write-back. As S4. -/
@[rust_fun
  "anchor_lang::accounts_regionfree::{core::ops::deref::DerefMut<anchor_lang::accounts_regionfree::Account<'info, @T>, @T>}::deref_mut"]
def anchor_lang.accounts_regionfree.Account.Insts.CoreOpsDerefDerefMut.deref_mut {T : Type _}
    (a : anchor_lang.accounts_regionfree.Account T) :
    Result (T × (T → anchor_lang.accounts_regionfree.Account T)) :=
  Aeneas.Std.Result.ok (a.data, fun d => { a with data := d })

end fff_vote

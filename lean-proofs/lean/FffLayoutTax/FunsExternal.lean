/- Hand-written fills for the items Aeneas leaves opaque in the layout model of Tax's raw pool
   readers (lean/FffLayoutTax, target 100). Each is a TRUST ASSUMPTION that must match the
   stand-in / real Anchor behaviour; listed in docs/batch-layout.md (gaps L1-L8). -/
module
public import Aeneas
public import FffLayoutTax.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.style.setOption false
set_option linter.style.longLine false
open fff_layout_tax
namespace fff_layout_tax

/-- Gap L1. `<amm::state::PoolState as Discriminator>::DISCRIMINATOR` — `opaque`: the real value
    is `sha256("account:PoolState")[..8]`, which the stand-in does not carry (it says `[0; 8]`).
    Proofs never see the value; the reader theorems take "the first 8 bytes are the AMM's
    discriminator" as a hypothesis stated against this constant. -/
@[rust_const
  "amm::state::{anchor_lang::Discriminator<amm::state::PoolState>}::DISCRIMINATOR"]
opaque amm.state.PoolState.Insts.Anchor_langDiscriminator.DISCRIMINATOR : Result (Slice Std.U8) :=
  Aeneas.Std.Result.ok (Slice.new Std.U8)

/-- Gap L2. `Pubkey == Pubkey` (derived `PartialEq` on `[u8; 32]`): byte equality. -/
@[rust_fun
  "anchor_lang::{core::cmp::PartialEq<anchor_lang::Pubkey, anchor_lang::Pubkey>}::eq"]
def anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq
  (a b : anchor_lang.Pubkey) : Result Bool :=
  ok (decide (a = b))

/-- Gap L3. `Pubkey::new_from_array(a)` = `Pubkey(a)`. -/
@[rust_fun "anchor_lang::{anchor_lang::Pubkey}::new_from_array"]
def anchor_lang.Pubkey.new_from_array (a : Array Std.U8 32#usize) : Result anchor_lang.Pubkey :=
  ok a

/-- Gap L5. `__pubkey_from_str` (base58 decode of a constant string) — `opaque`: only used for
    the native-mint constant in `read_pool_reserves`; no theorem depends on its value. -/
@[rust_fun "anchor_lang::__pubkey_from_str"]
opaque anchor_lang.__pubkey_from_str : Str → Result anchor_lang.Pubkey :=
  fun _ => Aeneas.Std.Result.ok (Array.repeat 32#usize 0#u8)

/-- Gap L4. `Pubkey::from_str(s)` = `Ok(__pubkey_from_str(s))`, as the stand-in body. -/
@[rust_fun
  "anchor_lang::{core::str::traits::FromStr<anchor_lang::Pubkey, ()>}::from_str"]
def anchor_lang.Pubkey.Insts.CoreStrTraitsFromStrTuple.from_str
  (s : Str) : Result (core.result.Result anchor_lang.Pubkey Unit) := do
  let p ← anchor_lang.__pubkey_from_str s
  ok (core.result.Result.Ok p)

/-- Gap L6. `*account.owner` (stand-in `OwnerRef(Pubkey)` with `Deref`): the owner key. -/
@[rust_fun
  "anchor_lang::{core::ops::deref::Deref<anchor_lang::OwnerRef, anchor_lang::Pubkey>}::deref"]
def anchor_lang.OwnerRef.Insts.CoreOpsDerefDerefPubkey.deref
  (o : anchor_lang.OwnerRef) : Result anchor_lang.Pubkey :=
  ok o

/-- Gap L7. `Pubkey::try_from(&[u8])`: `Ok` exactly when the slice has 32 bytes (as
    `<[u8; 32]>::try_from(&[u8])`), else `Err(())`. -/
@[rust_fun
  "anchor_lang::{core::convert::TryFrom<anchor_lang::Pubkey, &'a [u8], ()>}::try_from"]
def anchor_lang.Pubkey.Insts.CoreConvertTryFromSharedASliceU8Tuple.try_from
  (s : Slice Std.U8) : Result (core.result.Result anchor_lang.Pubkey Unit) :=
  if h : s.val.length = 32 then ok (core.result.Result.Ok (Array.from s.val (by simp [h])))
  else ok (core.result.Result.Err ())

/-- Gap L8. `account.data.borrow()` (stand-in `DataCell`): the account bytes. -/
@[rust_fun "anchor_lang::{anchor_lang::DataCell}::borrow"]
def anchor_lang.DataCell.borrow (c : anchor_lang.DataCell) : Result (alloc.vec.Vec Std.U8) :=
  ok c.bytes

end fff_layout_tax

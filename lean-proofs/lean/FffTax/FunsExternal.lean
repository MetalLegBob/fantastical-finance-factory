/- Hand-written fills for the items Aeneas leaves opaque in the Tax model (lean/FffTax). Each is
   a TRUST ASSUMPTION that must match Rust `core` / the stand-in exactly; listed in
   docs/batch-tax.md (gaps X6-X10). The first four are the same fills as FffPure's gaps 1-4. -/
module
public import Aeneas
public import FffTax.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.style.setOption false
set_option linter.style.longLine false
open fff_tax
namespace fff_tax

/-- Gap X6 (= FffPure gap 1). `<u64 as TryFrom<u128>>::try_from`. -/
@[rust_fun
  "core::convert::num::{core::convert::TryFrom<u64, u128, core::num::error::TryFromIntError>}::try_from"]
def U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from
  (i : Std.U128) : Result (core.result.Result Std.U64 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U64 i

/-- Gap X7 (= FffPure gap 2). `<Option<T> as Try>::branch`. -/
@[rust_fun
  "core::option::{core::ops::try_trait::Try<core::option::Option<@T>>}::branch"]
def core.option.Option.Insts.CoreOpsTry_traitTry.branch
  {T : Type _} (o : Option T) : Result (core.ops.control_flow.ControlFlow (Option Never) T) :=
  match o with
  | some v => Aeneas.Std.Result.ok (.Continue v)
  | none => Aeneas.Std.Result.ok (.Break none)

/-- Gap X8 (= FffPure gap 3). `<Option<T> as FromResidual<Option<!>>>::from_residual`. -/
@[rust_fun
  "core::option::{core::ops::try_trait::FromResidual<core::option::Option<@T>, core::option::Option<!>>}::from_residual"]
def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
  (T : Type _) (r : Option Never) : Result (Option T) :=
  Aeneas.Std.Result.ok none

/-- Gap X9 (= FffPure gap 4). `Result::ok`. -/
@[rust_fun "core::result::{core::result::Result<@T, @E>}::ok"]
def core.result.Result.ok
  {T : Type _} {E : Type _} (r : core.result.Result T E) : Result (Option T) :=
  match r with
  | .Ok x => Aeneas.Std.Result.ok (some x)
  | .Err _ => Aeneas.Std.Result.ok none

/-- Gap X10 (= staking S-gap, AMM A-gap). Derived `Pubkey == Pubkey`: byte equality. -/
@[rust_fun
  "anchor_lang::{core::cmp::PartialEq<anchor_lang::Pubkey, anchor_lang::Pubkey>}::eq"]
def anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq
  (a b : anchor_lang.Pubkey) : Result Bool :=
  Aeneas.Std.Result.ok (decide (a = b))

end fff_tax

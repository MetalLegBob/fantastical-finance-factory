/- Hand-written fills for the four standard-library items Aeneas leaves opaque when extracting
   the live helpers. Each is a TRUST ASSUMPTION: it must match Rust `core` exactly. Each one is
   listed, with its Rust source and the reason, in docs/gap-report.md. Keep them minimal. -/
module
public import Aeneas
public import FffPure.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.style.setOption false
set_option linter.style.longLine false
open fff_pure

/-- Gap 1. `<u64 as TryFrom<u128>>::try_from`: `Ok` when the value fits in a u64, else `Err`.
    Reuses Aeneas's own generic model `core.num.tryFromUScalar`. Rust:
    library/core/src/convert/num.rs (`try_from_upper_bounded!`). -/
@[rust_fun
  "core::convert::num::{core::convert::TryFrom<u64, u128, core::num::error::TryFromIntError>}::try_from"]
def U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from
  (i : Std.U128) : Result (core.result.Result Std.U64 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U64 i

/-- Gap 2. `<Option<T> as Try>::branch` (the first half of `?`): `Some v` continues with `v`,
    `None` breaks with `None`. Rust: library/core/src/option.rs, `impl Try for Option<T>`.
    Upstream: AeneasVerif/aeneas#1629. -/
@[rust_fun
  "core::option::{core::ops::try_trait::Try<core::option::Option<@T>>}::branch"]
def core.option.Option.Insts.CoreOpsTry_traitTry.branch
  {T : Type _} (o : Option T) : Result (core.ops.control_flow.ControlFlow (Option Never) T) :=
  match o with
  | some v => Aeneas.Std.Result.ok (.Continue v)
  | none => Aeneas.Std.Result.ok (.Break none)

/-- Gap 3. `<Option<T> as FromResidual<Option<!>>>::from_residual` (the second half of `?`):
    always `None` (the residual `Option<!>` can only be `None`). Rust: library/core/src/option.rs.
    Upstream: AeneasVerif/aeneas#1629. -/
@[rust_fun
  "core::option::{core::ops::try_trait::FromResidual<core::option::Option<@T>, core::option::Option<!>>}::from_residual"]
def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
  (T : Type _) (r : Option Never) : Result (Option T) :=
  Aeneas.Std.Result.ok none

/-- Gap 4. `Result::ok`: `Ok x` becomes `Some x`, `Err _` becomes `None`.
    Rust: library/core/src/result.rs. -/
@[rust_fun "core::result::{core::result::Result<@T, @E>}::ok"]
def core.result.Result.ok
  {T : Type _} {E : Type _} (r : core.result.Result T E) : Result (Option T) :=
  match r with
  | .Ok x => Aeneas.Std.Result.ok (some x)
  | .Err _ => Aeneas.Std.Result.ok none

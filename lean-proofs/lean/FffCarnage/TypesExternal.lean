/- Hand-written fill for the one type Aeneas leaves opaque in the Carnage model (gap C0). -/
module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error

/-- Gap C0. `core::mem::MaybeUninit<T>`. Charon pulls it in from the `vec!` plumbing; no
    translated function in this model builds or reads one, so its definition is never used.
    Filled as `T` itself (a `def`, not an axiom). -/
@[rust_type "core::mem::maybe_uninit::MaybeUninit"]
def core.mem.maybe_uninit.MaybeUninit (T : Type _) : Type _ := T

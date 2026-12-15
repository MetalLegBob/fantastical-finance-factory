/- Small rewriting facts about the four hand-written fills (FffPure/FunsExternal.lean) and the
   checked u64/u128 operations. Proofs here only restate Aeneas's own spec lemmas in a form
   that is easy to use; they add no new assumptions. -/
import FffPure.Funs
open Aeneas Aeneas.Std Result

namespace FffProofs

/-! ## The `?` operator on `Option` (gaps 2 and 3) -/

@[simp] theorem branch_some {T : Type} (v : T) :
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (some v)
      = ok (core.ops.control_flow.ControlFlow.Continue v) := rfl

@[simp] theorem branch_none {T : Type} :
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (none : Option T)
      = ok (core.ops.control_flow.ControlFlow.Break none) := rfl

@[simp] theorem from_residual_eq {T : Type} (r : Option Never) :
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual T r
      = ok none := rfl

/-! ## `u64::try_from(u128).ok()` (gaps 1 and 4) -/

/-- If the u128 value fits in a u64, `u64::try_from(x).ok()` is `Some` of the same number. -/
theorem try_from_ok_of_le (x : U128) (h : x.val ≤ U64.max) :
    ∃ y : U64, (do
        let r ← U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from x
        core.result.Result.ok r) = ok (some y) ∧ y.val = x.val := by
  refine ⟨UScalar.cast .U64 x, ?_, ?_⟩
  · simp [U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from, core.num.tryFromUScalar,
      core.result.Result.ok, h]
  · rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    simp [U64.max_eq] at h
    simp [UScalarTy.numBits]
    omega

/-- If `u64::try_from(x).ok()` gives `Some y`, then `y` is the same number as `x`. -/
theorem try_from_ok_val (x : U128) (y : U64)
    (h : (do
        let r ← U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from x
        core.result.Result.ok r) = ok (some y)) : y.val = x.val := by
  by_cases hx : x.val ≤ U64.max
  · obtain ⟨y', hy', hv⟩ := try_from_ok_of_le x hx
    rw [hy'] at h
    have := Result.ok_injective h
    cases this
    exact hv
  · simp [U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from, core.num.tryFromUScalar,
      core.result.Result.ok, hx] at h

@[simp] theorem result_ok_Ok {T E : Type} (y : T) :
    core.result.Result.ok (core.result.Result.Ok y : core.result.Result T E) = ok (some y) := rfl

@[simp] theorem result_ok_Err {T E : Type} (e : E) :
    core.result.Result.ok (core.result.Result.Err e : core.result.Result T E) = ok none := rfl

theorem cast_U64_val_of_le (x : U128) (h : x.val ≤ U64.max) :
    (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  simp [U64.max_eq] at h
  simp [UScalarTy.numBits]
  omega

theorem try_from_eq_of_le (x : U128) (h : x.val ≤ U64.max) :
    U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from x
      = ok (core.result.Result.Ok (UScalar.cast .U64 x)) := by
  simp [U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from, core.num.tryFromUScalar, h]

/-! ## Checked u128 / u64 arithmetic, restated -/

theorem U128.checked_mul_of_le (x y : U128) (h : x.val * y.val ≤ U128.max) :
    ∃ z, U128.checked_mul x y = some z ∧ z.val = x.val * y.val := by
  have := U128.checked_mul_bv_spec x y
  split at this
  · rename_i z hz; exact ⟨z, hz, this.2.1⟩
  · omega

theorem U128.checked_mul_some (x y z : U128) (h : U128.checked_mul x y = some z) :
    z.val = x.val * y.val := by
  have := U128.checked_mul_bv_spec x y
  rw [h] at this; exact this.2.1

theorem U128.checked_add_of_le (x y : U128) (h : x.val + y.val ≤ U128.max) :
    ∃ z, U128.checked_add x y = some z ∧ z.val = x.val + y.val := by
  have := U128.checked_add_bv_spec x y
  split at this
  · rename_i z hz; exact ⟨z, hz, this.2.1⟩
  · omega

theorem U128.checked_add_some (x y z : U128) (h : U128.checked_add x y = some z) :
    z.val = x.val + y.val := by
  have := U128.checked_add_bv_spec x y
  rw [h] at this; exact this.2.1

theorem U128.checked_div_of_ne (x y : U128) (h : y.val ≠ 0) :
    ∃ z, U128.checked_div x y = some z ∧ z.val = x.val / y.val := by
  have := U128.checked_div_bv_spec x y
  split at this
  · rename_i z hz; exact ⟨z, hz, this.2.1⟩
  · omega

theorem U128.checked_div_some (x y z : U128) (h : U128.checked_div x y = some z) :
    z.val = x.val / y.val := by
  have := U128.checked_div_bv_spec x y
  rw [h] at this; exact this.2.1

theorem U128.checked_sub_of_le (x y : U128) (h : y.val ≤ x.val) :
    ∃ z, U128.checked_sub x y = some z ∧ z.val = x.val - y.val := by
  have := U128.checked_sub_bv_spec x y
  split at this
  · rename_i z hz; exact ⟨z, hz, this.2.1⟩
  · omega

theorem U128.checked_sub_some (x y z : U128) (h : U128.checked_sub x y = some z) :
    y.val ≤ x.val ∧ z.val = x.val - y.val := by
  have := U128.checked_sub_bv_spec x y
  rw [h] at this; exact ⟨this.1, this.2.1⟩

theorem U64.checked_sub_of_le (x y : U64) (h : y.val ≤ x.val) :
    ∃ z, U64.checked_sub x y = some z ∧ z.val = x.val - y.val := by
  have := U64.checked_sub_bv_spec x y
  split at this
  · rename_i z hz; exact ⟨z, hz, this.2.1⟩
  · omega

end FffProofs

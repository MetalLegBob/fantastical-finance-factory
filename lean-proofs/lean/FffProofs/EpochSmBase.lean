/- Shared simp lemmas for the epoch state-machine model (`FffEpochSm`, crate rust/fff_epoch_sm,
   22 files byte-identical to programs/epoch-program/src at 09fa2c6fc, pinned in pins.toml).
   Nothing here is an assumption: each lemma is proven from the generated model or the gap fills
   (docs/batch-epoch.md, gaps E1-E33). -/
import FffProofs.Lemmas
import FffEpochSm.Funs
open Aeneas Aeneas.Std Result fff_epoch_sm

namespace FffProofs.EpochSm

abbrev ES := fff_epoch_sm.state.epoch_state.EpochState
abbrev AC := fff_epoch_sm.state.arb_config.ArbConfig

@[simp] theorem es_res_branch_ok {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T E)
      = ok (.Continue v) := rfl

@[simp] theorem es_res_branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E)
      = ok (.Break (.Err e)) := rfl

@[simp] theorem es_from_residual_same {T : Type} (e : anchor_lang.error.Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame anchor_lang.error.Error) (.Err e)
      = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

@[simp] theorem es_from_residual_epoch {T : Type} (e : errors.EpochErrorSm) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      anchor_lang.error.Error.Insts.CoreConvertFromEpochError (.Err e)
      = ok (.Err ()) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    anchor_lang.error.Error.Insts.CoreConvertFromEpochError.from]

@[simp] theorem es_from_epoch (e : errors.EpochErrorSm) :
    anchor_lang.error.Error.Insts.CoreConvertFromEpochError.from e = ok () := rfl

@[simp] theorem es_key_eq (a b : anchor_lang.Pubkey) :
    anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq a b = ok (decide (a = b)) := rfl

@[simp] theorem es_default_key :
    anchor_lang.Pubkey.Insts.CoreDefaultDefault.default = ok zeroKey := rfl

@[simp] theorem es_deref {T : Type} (a : anchor_lang.Account T) :
    anchor_lang.Account.Insts.CoreOpsDerefDeref.deref a = ok a.data := rfl

@[simp] theorem es_deref_mut {T : Type} (a : anchor_lang.Account T) :
    anchor_lang.Account.Insts.CoreOpsDerefDerefMut.deref_mut a
      = ok (a.data, fun d => { a with data := d }) := rfl

@[simp] theorem es_signer_key (s : anchor_lang.SignerData) :
    anchor_lang.SignerData.key s = ok s.info.key := rfl

@[simp] theorem es_account_key {T : Type} (a : anchor_lang.Account T) :
    anchor_lang.Account.key a = ok a.info.key := rfl

theorem u64_le_max (x : U64) : x.val ≤ U64.max := by
  have := x.hmax; simp [U64.max_eq] at *; omega


theorem ck_add_some (x y z : U64) (h : U64.checked_add x y = some z) :
    z.val = x.val + y.val ∧ x.val + y.val ≤ U64.max := by
  have := U64.checked_add_bv_spec x y
  rw [h] at this; exact ⟨this.2.1, this.1⟩

theorem ck_add_none (x y : U64) (h : U64.checked_add x y = none) :
    U64.max < x.val + y.val := by
  have := U64.checked_add_bv_spec x y
  rw [h] at this; exact this

theorem ck_add_of_le (x y : U64) (h : x.val + y.val ≤ U64.max) :
    ∃ z, U64.checked_add x y = some z ∧ z.val = x.val + y.val := by
  have := U64.checked_add_bv_spec x y
  split at this
  · rename_i z hz; exact ⟨z, hz, this.2.1⟩
  · omega

theorem bind_eq_ok_iff {α β : Type} (x : Result α) (f : α → Result β) (y : β) :
    (x >>= f) = ok y ↔ ∃ a, x = ok a ∧ f a = ok y := by
  constructor
  · intro h
    cases x with
    | ret a => exact ⟨a, rfl, by simpa using h⟩
    | vis i k => simp at h
    | div => simp at h
  · rintro ⟨a, rfl, h⟩; simpa using h

theorem sbind_eq_ok_iff {α β : Type} (x : Result α) (f : α → Result β) (y : β) :
    Aeneas.Std.bind x f = ok y ↔ ∃ a, x = ok a ∧ f a = ok y := by
  constructor
  · intro h
    cases x with
    | ret a => exact ⟨a, rfl, by simpa using h⟩
    | vis i k => simp at h
    | div => simp at h
  · rintro ⟨a, rfl, h⟩; simpa using h

end FffProofs.EpochSm

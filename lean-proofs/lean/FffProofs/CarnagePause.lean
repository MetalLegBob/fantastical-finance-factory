/- Target 44 (R): the 50-slot Carnage lock is covered by the consume pause only if
   `pause_slots ≥ 50`, and the live ArbConfig validator accepts 0-49.

   Live code: `state::arb_config::validate_arb_config_bounds` (translated, FffCarnage).
   Transcribed (labelled): `consume_pause_end_slot` (consume_randomness.rs:102-105) and the
   lock/deadline lines (consume_randomness.rs:319-325). consume_randomness.rs is in the Epoch
   batch's scope; the two lines are copied by hand below, matched against commit 09fa2c6fc. -/
import FffCarnage.Funs
import FffProofs.Lemmas
open Aeneas Aeneas.Std Result fff_carnage

namespace FffProofs.Carnage

/-- **Live code.** The validator accepts exactly: `pause ≤ 300`, `150 ≤ epoch length ≤ 216000`,
    `pause < epoch length`. -/
theorem validate_bounds_ok_iff (p e : U64) :
    state.arb_config.validate_arb_config_bounds p e = ok (.Ok ()) ↔
      (p.val ≤ 300 ∧ 150 ≤ e.val ∧ e.val ≤ 216000 ∧ p.val < e.val) := by
  unfold state.arb_config.validate_arb_config_bounds
  simp only [constants.MAX_PAUSE_SLOTS, constants.MIN_EPOCH_LENGTH_SLOTS,
    constants.MAX_EPOCH_LENGTH_SLOTS, core.ops.range.RangeInclusive.new,
    core.ops.range.RangeInclusive.contains, bind_ok]
  by_cases h1 : p.val ≤ 300 <;> by_cases h2 : 150 ≤ e.val <;> by_cases h3 : e.val ≤ 216000 <;>
    by_cases h4 : p.val < e.val <;>
    simp [h1, h2, h3, h4, anchor_lang.error.Error.Insts.CoreConvertFromEpochError.from,
      core.cmp.PartialOrdU64, core.cmp.impls.PartialOrdU64.le, core.cmp.impls.PartialOrdU64.lt]

/-! ### Transcription of consume_randomness.rs:102-105 and :319-325 -/

/-- `slot.checked_add(pause_slots).map(|end| end.max(current_pause_end))`. -/
def pauseEnd (cur slot p : Nat) : Option Nat :=
  if slot + p ≤ U64.max then some (max (slot + p) cur) else none

/-- `clock.slot.checked_add(CARNAGE_LOCK_SLOTS)` with `CARNAGE_LOCK_SLOTS = 50`. -/
def lockEnd (slot : Nat) : Option Nat :=
  if slot + 50 ≤ U64.max then some (slot + 50) else none

/-- The pause set by consume covers the whole Carnage lock window (pause end ≥ lock end)
    exactly when `pause_slots ≥ 50` or an older, longer pause is still running. -/
theorem pause_covers_lock_iff (cur slot p e l : Nat)
    (he : pauseEnd cur slot p = some e) (hl : lockEnd slot = some l) :
    l ≤ e ↔ (50 ≤ p ∨ slot + 50 ≤ cur) := by
  unfold pauseEnd at he; unfold lockEnd at hl
  split at he <;> split at hl <;> simp_all <;> omega

/-- **Target 44 counter-state.** Every `pause_slots` in 0-49 passes the live validator (here
    with the live mainnet epoch length 9000), and then, with no older pause running
    (`cur ≤ slot`), the pause ends `50 - p` slots before the Carnage lock does. -/
theorem lock_uncovered_counter_state (p : U64) (hp : p.val < 50) (slot cur : Nat)
    (hcur : cur ≤ slot) (hslot : slot + 50 ≤ U64.max) :
    state.arb_config.validate_arb_config_bounds p 9000#u64 = ok (.Ok ()) ∧
    pauseEnd cur slot p.val = some (slot + p.val) ∧ lockEnd slot = some (slot + 50) ∧
    slot + p.val < slot + 50 := by
  refine ⟨(validate_bounds_ok_iff p 9000#u64).mpr (by simp; omega), ?_, ?_, by omega⟩
  · unfold pauseEnd; rw [ite_eq_left_iff.mpr (fun h => absurd (by omega) h)]; simp; omega
  · unfold lockEnd; simp [hslot]

/-- Concrete instance: `pause_slots = 0` is accepted. -/
theorem validator_accepts_zero : state.arb_config.validate_arb_config_bounds 0#u64 9000#u64 = ok (.Ok ()) :=
  (validate_bounds_ok_iff _ _).mpr (by simp)

/-- The mainnet value (ArbConfig AMnr7LDN…, read 2026-12-14, slot 481564633): pause 75,
    epoch length 9000 — accepted, and it covers the lock. -/
theorem mainnet_pause_accepted : state.arb_config.validate_arb_config_bounds 75#u64 9000#u64 = ok (.Ok ()) :=
  (validate_bounds_ok_iff _ _).mpr (by simp)

theorem mainnet_pause_covers (cur slot e l : Nat)
    (he : pauseEnd cur slot 75 = some e) (hl : lockEnd slot = some l) : l ≤ e :=
  (pause_covers_lock_iff cur slot 75 e l he hl).mpr (Or.inl (by norm_num))

end FffProofs.Carnage

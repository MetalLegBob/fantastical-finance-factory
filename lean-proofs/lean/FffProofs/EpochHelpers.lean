/- Targets 62, 63 and the epoch side of 67: the live timing helpers of the epoch program
   (trigger_epoch_transition.rs:116-141, retry_epoch_vrf.rs:93-109, helpers/vrf.rs:13-30,
   consume_randomness.rs:102-105), as exact formulas on natural numbers. No assumptions: none of
   these helpers touches an opaque call. -/
import FffProofs.EpochSmBase
open Aeneas Aeneas.Std Result fff_epoch_sm

namespace FffProofs.EpochSm

/-- `is_epoch_due`: true exactly when `start + len` does not overflow and `slot ≥ start + len`. -/
theorem is_epoch_due_eq (slot st len : U64) :
    instructions.trigger_epoch_transition.is_epoch_due slot st len
      = ok (decide (st.val + len.val ≤ U64.max ∧ st.val + len.val ≤ slot.val)) := by
  unfold instructions.trigger_epoch_transition.is_epoch_due
    instructions.trigger_epoch_transition.epoch_due_slot
  rcases h : U64.checked_add st len with _ | d
  · have := ck_add_none _ _ h; simp; omega
  · obtain ⟨hd, hl⟩ := ck_add_some _ _ _ h
    simp [hl, hd]

/-- The grace window is open exactly when `slot ≥ start + len + 300`
    (inclusive), unless that sum overflows u64 (then it is closed). -/
theorem is_grace_open_eq (slot st len : U64) :
    instructions.trigger_epoch_transition.is_grace_open slot st len
      = ok (decide (st.val + len.val + 300 ≤ U64.max ∧ st.val + len.val + 300 ≤ slot.val)) := by
  unfold instructions.trigger_epoch_transition.is_grace_open
    instructions.trigger_epoch_transition.epoch_due_slot
  rcases h : U64.checked_add st len with _ | d
  · have := ck_add_none _ _ h
    simp [core.option.Option.and_then]; omega
  · obtain ⟨hd, hl⟩ := ck_add_some _ _ _ h
    simp only [core.option.Option.and_then, constants.GRACE_SLOTS,
      instructions.trigger_epoch_transition.is_grace_open.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once]
    rcases h2 : U64.checked_add d 300#u64 with _ | g
    · have := ck_add_none _ _ h2
      simp [h2] at this ⊢; omega
    · obtain ⟨hg, hl2⟩ := ck_add_some _ _ _ h2
      simp [h2] at hg hl2 ⊢; simp only [← Bool.decide_and, decide_eq_decide]; omega


theorem sat_sub_val (x y : U64) : (core.num.U64.saturating_sub x y).val = x.val - y.val := by
  have hx := u64_le_max x
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val]
  simp [U64.max_eq] at hx
  rw [BitVec.toNat_ofNat]; simp; omega

/-- Target 62/63, helper level: the public retry window opens strictly after
    `request + 300 + 300`, i.e. from `request + 601`; closed if that sum overflows. -/
theorem is_public_retry_open_eq (slot req : U64) :
    instructions.retry_epoch_vrf.is_public_retry_open slot req
      = ok (decide (req.val + 600 ≤ U64.max ∧ req.val + 600 < slot.val)) := by
  unfold instructions.retry_epoch_vrf.is_public_retry_open
  simp only [lift, constants.VRF_TIMEOUT_SLOTS, constants.GRACE_SLOTS, core.option.Option.and_then,
    core.option.Option.map, bind_tc_ok,
    instructions.retry_epoch_vrf.is_public_retry_open.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once,
    instructions.retry_epoch_vrf.is_public_retry_open.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once]
  rcases h : U64.checked_add req 300#u64 with _ | d
  · have := ck_add_none _ _ h; simp at this ⊢; omega
  · obtain ⟨hd, hl⟩ := ck_add_some _ _ _ h
    rcases h2 : U64.checked_add d 300#u64 with _ | g
    · have := ck_add_none _ _ h2; simp [h2] at this hd ⊢; omega
    · obtain ⟨hg, hl2⟩ := ck_add_some _ _ _ h2
      simp [h2] at hg hl2 hd ⊢; simp only [← Bool.decide_and, decide_eq_decide]; omega

/-- Target 62, helper level: a retry keeps a full reveal window exactly when
    `slot + 300 < transition_start + 1200` (and neither sum overflows). -/
theorem retry_preserves_full_reveal_window_eq (slot ts : U64) :
    instructions.retry_epoch_vrf.retry_preserves_full_reveal_window slot ts
      = ok (decide (slot.val + 300 ≤ U64.max ∧ ts.val + 1200 ≤ U64.max ∧
          slot.val + 300 < ts.val + 1200)) := by
  unfold instructions.retry_epoch_vrf.retry_preserves_full_reveal_window
  simp only [lift, constants.VRF_TIMEOUT_SLOTS, constants.MAX_VRF_PENDING_SLOTS,
    core.option.Option.zip, core.option.Option.map,
    instructions.retry_epoch_vrf.retry_preserves_full_reveal_window.closure.Insts.CoreOpsFunctionFnOnceTuplePairU64U64Bool.call_once]
  rcases h : U64.checked_add slot 300#u64 with _ | d
  · have := ck_add_none _ _ h; simp at this ⊢; omega
  · obtain ⟨hd, hl⟩ := ck_add_some _ _ _ h
    rcases h2 : U64.checked_add ts 1200#u64 with _ | g
    · have := ck_add_none _ _ h2; simp at this hd ⊢; omega
    · obtain ⟨hg, hl2⟩ := ck_add_some _ _ _ h2
      simp at hg hl2 hd hl ⊢; simp only [← Bool.decide_and, decide_eq_decide]; omega

/-- Target 62/60, helper level: the terminal-fallback reason. `Some 2` once the generation is
    1200 slots old; else `Some 1` after the 3rd request has had its 300-slot window; else none. -/
theorem terminal_vrf_reason_eq (slot ts req : U64) (att : U8) :
    helpers.vrf.terminal_vrf_reason slot ts req att
      = ok (if 1200 ≤ slot.val - ts.val then some 2#u8
            else if 3 ≤ att.val ∧ 300 < slot.val - req.val then some 1#u8 else none) := by
  unfold helpers.vrf.terminal_vrf_reason
  simp only [lift, constants.MAX_VRF_PENDING_SLOTS, constants.MAX_VRF_ATTEMPTS,
    constants.VRF_TIMEOUT_SLOTS, helpers.vrf.VRF_FALLBACK_REASON_ABSOLUTE_AGE,
    helpers.vrf.VRF_FALLBACK_REASON_FINAL_ATTEMPT]
  have e1 := sat_sub_val slot ts
  have e2 := sat_sub_val slot req
  generalize core.num.U64.saturating_sub slot ts = a at *
  generalize core.num.U64.saturating_sub slot req = b at *
  have : (3#u8).val = 3 := rfl
  have : (300#u64).val = 300 := rfl
  have : (1200#u64).val = 1200 := rfl
  simp only [GE.ge, GT.gt, UScalar.le_equiv, UScalar.lt_equiv, bind_ok] at *
  simp only [*]
  split_ifs <;> first | rfl | omega

/-- Target 67 (epoch side), helper level: consume's new pause end is
    `max (slot + pause, old)`, so it is never earlier than the old one; `none` (an error in the
    handler) only on u64 overflow. -/
theorem consume_pause_end_slot_eq (old slot pause : U64) :
    instructions.consume_randomness.consume_pause_end_slot old slot pause
      = ok (match U64.checked_add slot pause with
            | none => none
            | some x => some (core.cmp.impls.OrdU64.max x old)) := by
  unfold instructions.consume_randomness.consume_pause_end_slot
  rcases h : U64.checked_add slot pause with _ | x <;>
    simp [lift, core.option.Option.map,
      instructions.consume_randomness.consume_pause_end_slot.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once]

theorem consume_pause_end_never_shortens (old slot pause r : U64)
    (h : instructions.consume_randomness.consume_pause_end_slot old slot pause = ok (some r)) :
    old.val ≤ r.val ∧ slot.val + pause.val ≤ r.val := by
  rw [consume_pause_end_slot_eq] at h
  rcases h1 : U64.checked_add slot pause with _ | x <;> simp [h1] at h
  obtain ⟨hx, -⟩ := ck_add_some _ _ _ h1
  subst h
  have := core.cmp.impls.OrdU64.max_val x old
  omega

/-! ## ArbConfig validators (target 69, helper level) -/

theorem spec_eq_ok {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ x, m = ok x ∧ p x := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

def NoZero (keys : Slice anchor_lang.Pubkey) : Prop := ∀ k ∈ keys.val, k ≠ zeroKey

instance (keys : Slice anchor_lang.Pubkey) : Decidable (NoZero keys) := by
  unfold NoZero; infer_instance

/-- What `validate_no_zero_pubkeys` returns. -/
def noZeroRes (keys : Slice anchor_lang.Pubkey) : core.result.Result Unit anchor_lang.error.Error :=
  if NoZero keys then .Ok () else .Err ()

theorem no_zero_spec (keys : Slice anchor_lang.Pubkey) :
    fff_epoch_sm.state.arb_config.validate_no_zero_pubkeys keys
      = ok (if NoZero keys then .Ok () else .Err ()) := by
  unfold fff_epoch_sm.state.arb_config.validate_no_zero_pubkeys
    fff_epoch_sm.state.arb_config.validate_no_zero_pubkeys_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  have := loop.spec_decr_nat (fun it : core.slice.iter.Iter anchor_lang.Pubkey => keys.length - it.i)
    (fun it => it.slice = keys ∧ it.i ≤ keys.length ∧
      ∀ j (hj : j < it.i) (hl : j < keys.val.length), keys.val[j] ≠ zeroKey)
    (fun r => r = noZeroRes keys)
    fff_epoch_sm.state.arb_config.validate_no_zero_pubkeys_loop.body ⟨keys, 0⟩ ?_ ?_
  · obtain ⟨x, hx, hp⟩ := spec_eq_ok this
    rw [hx, hp]; rfl
  · rintro ⟨s, i⟩ ⟨hs, hi, hall⟩
    simp only at hs hi hall; subst hs
    unfold fff_epoch_sm.state.arb_config.validate_no_zero_pubkeys_loop.body
    simp only [core.slice.iter.IteratorSliceIter.next, Slice.len_val]
    by_cases hlt : i < s.val.length
    · have hlt' : i < s.length := hlt
      simp only [hlt', _root_.dite_true, bind_tc_ok, bind_ok, es_default_key,
        core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, es_key_eq,
        decide_not, Bool.decide_eq_true]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      by_cases hz : s.val[i] = zeroKey
      · have : ¬ NoZero s := fun h => h _ (List.getElem_mem hlt) hz
        simp [noZeroRes, this]
        split
        · simp
        · rename_i h; exact absurd hz h
      · simp
        split
        · rename_i h; exact absurd h hz
        simp only [WP.spec_ok]
        refine ⟨trivial, by omega, fun j hj hl => ?_, by omega⟩
        rcases Nat.lt_or_ge j i with h | h
        · exact hall j h hl
        · have : j = i := by omega
          subst this; exact hz
    · have hlt' : ¬ i < s.length := hlt
      have : NoZero s := by
        intro k hk
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk
        exact hall j (by omega) hj
      simp [hlt', noZeroRes, this]
  · simp


@[simp] theorem es_key_ne (a b : anchor_lang.Pubkey) :
    core.cmp.impls.PartialEqShared.ne anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey a b
      = ok (decide (a ≠ b)) := by
  simp [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default]

/-- The role-separation rule the live code enforces: the authority differs from every other
    role, neither keeper wallet is a pause role, and the two pause roles differ.
    `wallet_a = wallet_b` is allowed. -/
def RolesDistinct (a wa wb pa pt : anchor_lang.Pubkey) : Prop :=
  a ≠ wa ∧ a ≠ wb ∧ a ≠ pa ∧ a ≠ pt ∧ wa ≠ pa ∧ wa ≠ pt ∧ wb ≠ pa ∧ wb ≠ pt ∧ pa ≠ pt

instance (a wa wb pa pt : anchor_lang.Pubkey) : Decidable (RolesDistinct a wa wb pa pt) := by
  unfold RolesDistinct; infer_instance

theorem role_overlap_spec (a wa wb pa pt : anchor_lang.Pubkey) :
    fff_epoch_sm.state.arb_config.validate_role_overlap a wa wb pa pt
      = ok (if RolesDistinct a wa wb pa pt then .Ok () else .Err ()) := by
  unfold fff_epoch_sm.state.arb_config.validate_role_overlap RolesDistinct
  simp only [es_key_ne, bind_ok, es_from_epoch, decide_eq_true_eq]
  split_ifs <;> simp_all

/-- The numeric bounds: `pause ≤ 300`, `150 ≤ len ≤ 216000`, `pause < len`. -/
def BoundsOK (pause len : U64) : Prop :=
  pause.val ≤ 300 ∧ 150 ≤ len.val ∧ len.val ≤ 216000 ∧ pause.val < len.val

instance (pause len : U64) : Decidable (BoundsOK pause len) := by
  unfold BoundsOK; infer_instance

theorem bounds_spec (pause len : U64) :
    fff_epoch_sm.state.arb_config.validate_arb_config_bounds pause len
      = ok (if BoundsOK pause len then .Ok () else .Err ()) := by
  unfold fff_epoch_sm.state.arb_config.validate_arb_config_bounds BoundsOK
  simp only [constants.MAX_PAUSE_SLOTS, constants.MIN_EPOCH_LENGTH_SLOTS,
    constants.MAX_EPOCH_LENGTH_SLOTS, core.ops.range.RangeInclusive.new,
    core.ops.range.RangeInclusive.contains, bind_ok]
  by_cases h1 : pause.val ≤ 300 <;> by_cases h2 : 150 ≤ len.val <;>
    by_cases h3 : len.val ≤ 216000 <;> by_cases h4 : pause.val < len.val <;>
    simp [h1, h2, h3, h4, UScalar.le_equiv, UScalar.lt_equiv,
      core.cmp.impls.PartialOrdU64.le]

end FffProofs.EpochSm

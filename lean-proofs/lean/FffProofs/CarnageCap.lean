/- Target 45: the live NS-1 Carnage buy cap (`carnage_buy_cap_lamports`,
   programs/epoch-program/src/helpers/carnage_execution.rs:490-506 at 09fa2c6fc, byte-identical copy
   in rust/fff_carnage, machine-translated in lean/FffCarnage). -/
import FffCarnage.Funs
import FffProofs.Lemmas
open Aeneas Aeneas.Std Result fff_carnage
namespace FffProofs.Carnage

/-- Round-trip friction f = buy + sell + 2 × AMM_FEE_BPS (100). -/
def friction (b s : Nat) : Nat := b + s + 200

/-- The cap as a number: floor(R × f × 25 / 540_000) (NUM = 25, 10_000 × DEN = 540_000). -/
def capVal (b s R : Nat) : Nat := R * friction b s * 25 / 540000

@[step]
theorem friction_spec (b s : U16) :
    helpers.carnage_execution.carnage_friction_bps b s ⦃ f => f.val = friction b.val s.val ⦄ := by
  unfold helpers.carnage_execution.carnage_friction_bps friction
  step*
  simp_all [constants.AMM_FEE_BPS]


/-- A spec on a computation that succeeds, as an equation. -/
theorem spec_eq_ok {α} (m : Result α) (p : α → Prop) (h : m ⦃ v => p v ⦄) :
    ∃ v, m = ok v ∧ p v := by
  cases hc : m with
  | ret v => rw [hc] at h; exact ⟨v, rfl, (WP.spec_ok v).mp h⟩
  | vis e k => rw [hc] at h; exact ((WP.spec_vis e k).mp h).elim
  | div => rw [hc] at h; exact (WP.spec_div.mp h).elim

/-- `carnage_friction_bps` as an equation. -/
theorem friction_eq (b s : U16) :
    ∃ f : U32, helpers.carnage_execution.carnage_friction_bps b s = ok f ∧
      f.val = friction b.val s.val :=
  spec_eq_ok _ _ (friction_spec b s)

/-- The cap's u128 pipeline `(R * f * 25) / (10000 * 54)`: no step can overflow (R < 2^64,
    f ≤ 131270), so every checked operation returns `Some`. -/
theorem cap_pipeline (b s : U16) (R : U64) (f : U32) (hf : f.val = friction b.val s.val) :
    ∃ z1 z2 z3 : U128,
      U128.checked_mul (UScalar.cast .U128 R) (UScalar.cast .U128 f) = some z1 ∧
      U128.checked_mul z1 (UScalar.cast .U128 (25#u64 : U64)) = some z2 ∧
      U128.checked_div z2 540000#u128 = some z3 ∧
      z3.val = capVal b.val s.val R.val := by
  have hb := b.hBounds; have hs := s.hBounds; have hR := R.hBounds
  simp only [UScalarTy.numBits] at hb hs hR
  have hi : (UScalar.cast .U128 R).val = R.val := by simp
  have hi1 : (UScalar.cast .U128 f).val = f.val := by simp
  have hfb : f.val ≤ 131270 := by simp [hf, friction]; omega
  obtain ⟨z1, hz1, hz1v⟩ := FffProofs.U128.checked_mul_of_le (UScalar.cast .U128 R)
    (UScalar.cast .U128 f)
    (by rw [hi, hi1]; simp [U128.max, U128.numBits]; nlinarith [Nat.mul_le_mul hR.le hfb])
  have h25 : (UScalar.cast .U128 (25#u64 : U64)).val = 25 := by simp
  obtain ⟨z2, hz2, hz2v⟩ := FffProofs.U128.checked_mul_of_le z1 (UScalar.cast .U128 (25#u64 : U64))
    (by rw [hz1v, hi, hi1, h25]; simp [U128.max, U128.numBits]; nlinarith [Nat.mul_le_mul hR.le hfb])
  obtain ⟨z3, hz3, hz3v⟩ := FffProofs.U128.checked_div_of_ne z2 540000#u128 (by simp)
  exact ⟨z1, z2, z3, hz1, hz2, hz3, by rw [hz3v, hz2v, hz1v, hi, hi1, h25, hf]; simp [capVal]⟩

theorem cap_den : (10000#u128 * UScalar.cast .U128 (54#u64 : U64)) = ok 540000#u128 := by rfl

/-- **Target 45 (live code).** When the cap fits in a u64, `carnage_buy_cap_lamports` returns
    exactly `floor(R * (buy + sell + 200) * 25 / 540000)`. -/
theorem cap_ok (b s : U16) (R : U64) (h : capVal b.val s.val R.val ≤ U64.max) :
    ∃ c : U64, helpers.carnage_execution.carnage_buy_cap_lamports b s R = ok (.Ok c) ∧
      c.val = capVal b.val s.val R.val := by
  obtain ⟨f, hf, hfv⟩ := friction_eq b s
  obtain ⟨z1, z2, z3, hz1, hz2, hz3, hv⟩ := cap_pipeline b s R f hfv
  have hle : z3.val ≤ U64.max := by rw [hv]; exact h
  refine ⟨UScalar.cast .U64 z3, ?_, ?_⟩
  · simp [helpers.carnage_execution.carnage_buy_cap_lamports, lift, hf, hz1, hz2, hz3, cap_den,
      core.option.Option.and_then,
      helpers.carnage_execution.carnage_buy_cap_lamports.closure.Insts.CoreOpsFunctionFnOnceTupleU128OptionU128.call_once,
      helpers.carnage_execution.carnage_buy_cap_lamports.closure_1.Insts.CoreOpsFunctionFnOnceTupleU128OptionU128.call_once,
      constants.CARNAGE_CAP_K_NUM, constants.CARNAGE_CAP_K_DEN,
      core.result.Result.Insts.CoreOpsTry.branch,
      fff_carnage.U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from, core.num.tryFromUScalar, hle]
  · rw [← hv, UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
    simp [UScalarTy.numBits]; simp [U64.max, U64.numBits] at h; omega

/-- **Target 45 (live code).** When the cap does not fit in a u64, the handler gets an error
    (never a silently truncated cap). -/
theorem cap_err (b s : U16) (R : U64) (h : U64.max < capVal b.val s.val R.val) :
    ∀ c : U64, helpers.carnage_execution.carnage_buy_cap_lamports b s R ≠ ok (.Ok c) := by
  intro c
  obtain ⟨f, hf, hfv⟩ := friction_eq b s
  obtain ⟨z1, z2, z3, hz1, hz2, hz3, hv⟩ := cap_pipeline b s R f hfv
  have hle : ¬ z3.val ≤ U64.max := by rw [hv]; omega
  simp [helpers.carnage_execution.carnage_buy_cap_lamports, lift, hf, hz1, hz2, hz3, cap_den,
      core.option.Option.and_then,
      helpers.carnage_execution.carnage_buy_cap_lamports.closure.Insts.CoreOpsFunctionFnOnceTupleU128OptionU128.call_once,
      helpers.carnage_execution.carnage_buy_cap_lamports.closure_1.Insts.CoreOpsFunctionFnOnceTupleU128OptionU128.call_once,
      constants.CARNAGE_CAP_K_NUM, constants.CARNAGE_CAP_K_DEN,
      core.result.Result.Insts.CoreOpsTry.branch,
      fff_carnage.U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from, core.num.tryFromUScalar, hle,
      helpers.carnage_execution.carnage_buy_cap_lamports.closure_2.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once,
      anchor_lang.error.Error.Insts.CoreConvertFromEpochError.from]

/-! ### Properties of the cap formula (plain arithmetic) -/

theorem capVal_zero (b s : Nat) : capVal b s 0 = 0 := by simp [capVal]

/-- The cap is strictly below the reserve whenever the reserve is non-zero and
    `buy + sell < 21400` bps (friction below 21600). Every live tax pair is at most
    1400 + 1400 (FffProofs.Epoch: rates are 100-400 or 1100-1400). -/
theorem capVal_lt (b s R : Nat) (hR : 0 < R) (hbs : b + s < 21400) : capVal b s R < R := by
  unfold capVal friction
  apply Nat.div_lt_of_lt_mul
  have : R * (b + s + 200) < R * 21600 := Nat.mul_lt_mul_of_pos_left (by omega) hR
  nlinarith

/-- Boundary: with `buy + sell ≥ 21400` the formula reaches or passes the reserve, so the
    `cap < R` half of target 45 needs the live tax range (it is not true for every u16 pair). -/
theorem capVal_ge (b s R : Nat) (hbs : 21400 ≤ b + s) : R ≤ capVal b s R := by
  unfold capVal friction
  apply (Nat.le_div_iff_mul_le (by norm_num)).mpr
  have : R * 21600 ≤ R * (b + s + 200) := Nat.mul_le_mul_left _ (by omega)
  nlinarith

theorem capVal_mono_R (b s R R' : Nat) (h : R ≤ R') : capVal b s R ≤ capVal b s R' := by
  unfold capVal
  apply Nat.div_le_div_right
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)

theorem capVal_mono_f (b s b' s' R : Nat) (h : b + s ≤ b' + s') :
    capVal b s R ≤ capVal b' s' R := by
  unfold capVal friction
  apply Nat.div_le_div_right
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

/-- **Target 45, live code, combined.** For any u64 reserve and any tax pair with
    `buy + sell < 21400` (all live pairs), `carnage_buy_cap_lamports` never errors, returns
    exactly `floor(R × (buy + sell + 200) × 25 / 540000)`, and that is `< R` when `R > 0`
    (and `0` when `R = 0`). -/
theorem cap_live (b s : U16) (R : U64) (hbs : b.val + s.val < 21400) :
    ∃ c : U64, helpers.carnage_execution.carnage_buy_cap_lamports b s R = ok (.Ok c) ∧
      c.val = capVal b.val s.val R.val ∧ (0 < R.val → c.val < R.val) ∧
      (R.val = 0 → c.val = 0) := by
  have hR := R.hBounds
  have hle : capVal b.val s.val R.val ≤ U64.max := by
    rcases Nat.eq_zero_or_pos R.val with h0 | hpos
    · rw [h0, capVal_zero]; simp
    · have := capVal_lt _ _ _ hpos hbs
      simp [U64.max, U64.numBits] at hR ⊢; omega
  obtain ⟨c, hc, hv⟩ := cap_ok b s R hle
  refine ⟨c, hc, hv, fun hpos => hv ▸ capVal_lt _ _ _ hpos hbs, fun h0 => by rw [hv, h0, capVal_zero]⟩

/-- Non-vacuity: 1,000 SOL reserve, taxes 100 + 1100 bps: cap = 64,814,814,814 lamports
    (≈ 64.8 SOL), strictly below the reserve. -/
theorem cap_witness : capVal 100 1100 1000000000000 = 64814814814 := by decide

/-- The error branch is reachable only outside the live tax range: max u16 taxes and a
    max u64 reserve overflow the u64 result. -/
theorem cap_err_reachable : U64.max < capVal 65535 65535 U64.max := by simp [capVal, friction, U64.max, U64.numBits]

end FffProofs.Carnage

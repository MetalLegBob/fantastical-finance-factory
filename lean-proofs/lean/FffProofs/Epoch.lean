/- Targets 31, 33, 53: the epoch tax regime and the Carnage decision.
   Rust (09fa2c6fc): programs/epoch-program/src/helpers/tax_derivation.rs, helpers/carnage.rs,
   with constants.rs and state/enums.rs copied verbatim. The Aeneas model needed no fills.
   `m ⦃ r => P r ⦄` means: m always returns `ok r` (never fails, never diverges) and P r holds. -/
import FffEpoch.Funs
import Mathlib.Tactic.IntervalCases
open Aeneas Aeneas.Std Result fff_epoch

namespace FffProofs.Epoch

/-- The LOW rate a byte selects: LOW_RATES[b % 4] = 100, 200, 300 or 400 bps. -/
def lowOf (b : U8) : Nat := 100 * (b.val % 4 + 1)
/-- The HIGH rate a byte selects: HIGH_RATES[b % 4] = 1100, 1200, 1300 or 1400 bps. -/
def highOf (b : U8) : Nat := 1000 + 100 * (b.val % 4 + 1)

def opp : state.enums.Token → state.enums.Token
  | .Crime => .Fraud
  | .Fraud => .Crime

theorem low_rates_at (b : U8) (i : Usize) (hi : i.val = b.val % 4) :
    Array.index_usize helpers.tax_derivation.LOW_RATES i ⦃ x => x.val = lowOf b ⦄ := by
  have h4 : b.val % 4 < 4 := Nat.mod_lt _ (by norm_num)
  unfold lowOf helpers.tax_derivation.LOW_RATES
  generalize hk : b.val % 4 = k at *
  interval_cases k <;> simp [Array.index_usize, hi, WP.spec_ok]

theorem high_rates_at (b : U8) (i : Usize) (hi : i.val = b.val % 4) :
    Array.index_usize helpers.tax_derivation.HIGH_RATES i ⦃ x => x.val = highOf b ⦄ := by
  have h4 : b.val % 4 < 4 := Nat.mod_lt _ (by norm_num)
  unfold highOf helpers.tax_derivation.HIGH_RATES
  generalize hk : b.val % 4 = k at *
  interval_cases k <;> simp [Array.index_usize, hi, WP.spec_ok]

theorem low_get (b : U8) (i : Usize) (hi : i.val = b.val % 4)
    (h : i.val < helpers.tax_derivation.LOW_RATES.val.length) :
    (helpers.tax_derivation.LOW_RATES.val[i.val]'h).val = lowOf b := by
  unfold lowOf
  have h4 : b.val % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rcases (by omega : b.val % 4 = 0 ∨ b.val % 4 = 1 ∨ b.val % 4 = 2 ∨ b.val % 4 = 3)
    with h' | h' | h' | h' <;> simp only [hi, h'] <;> simp [helpers.tax_derivation.LOW_RATES]

theorem high_get (b : U8) (i : Usize) (hi : i.val = b.val % 4)
    (h : i.val < helpers.tax_derivation.HIGH_RATES.val.length) :
    (helpers.tax_derivation.HIGH_RATES.val[i.val]'h).val = highOf b := by
  unfold highOf
  have h4 : b.val % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rcases (by omega : b.val % 4 = 0 ∨ b.val % 4 = 1 ∨ b.val % 4 = 2 ∨ b.val % 4 = 3)
    with h' | h' | h' | h' <;> simp only [hi, h'] <;> simp [helpers.tax_derivation.HIGH_RATES]

theorem cast_idx (a b : U8) (i : Usize) (h2 : b.val = a.val % 4)
    (h3 : i = UScalar.cast .Usize b) : i.val = a.val % 4 := by
  rw [h3, U8.cast_Usize_val_eq, h2]

theorem opposite_spec (t : state.enums.Token) : state.enums.Token.opposite t = ok (opp t) := by
  cases t <;> rfl

/-- What `derive_taxes` returns, for EVERY 32-byte VRF output and either prior cheap side. -/
def RatesOK (v : Array U8 32#usize) (cur : state.enums.Token)
    (cfg : helpers.tax_derivation.TaxConfig) : Prop :=
  cfg.cheap_side = (if (v.val[0]!).val < 192 then opp cur else cur) ∧
  (cfg.cheap_side = .Crime →
    cfg.crime_buy_tax_bps.val = lowOf (v.val[1]!) ∧ cfg.crime_sell_tax_bps.val = highOf (v.val[2]!) ∧
    cfg.fraud_buy_tax_bps.val = highOf (v.val[4]!) ∧ cfg.fraud_sell_tax_bps.val = lowOf (v.val[3]!)) ∧
  (cfg.cheap_side = .Fraud →
    cfg.crime_buy_tax_bps.val = highOf (v.val[2]!) ∧ cfg.crime_sell_tax_bps.val = lowOf (v.val[1]!) ∧
    cfg.fraud_buy_tax_bps.val = lowOf (v.val[3]!) ∧ cfg.fraud_sell_tax_bps.val = highOf (v.val[4]!))

theorem derive_taxes_spec (v : Array U8 32#usize) (cur : state.enums.Token) :
    helpers.tax_derivation.derive_taxes v cur ⦃ cfg => RatesOK v cur cfg ⦄ := by
  unfold helpers.tax_derivation.derive_taxes
  step*
  have hlen : v.val.length = 32 := by have := v.property; simpa using this
  have e0 : i = v.val[0]! := by rw [i_post]; simp [hlen]
  have e1 : i1 = v.val[1]! := by rw [i1_post]; simp [hlen]
  have e2 : i4 = v.val[2]! := by rw [i4_post]; simp [hlen]
  have e3 : i7 = v.val[3]! := by rw [i7_post]; simp [hlen]
  have e4 : i10 = v.val[4]! := by rw [i10_post]; simp [hlen]
  have cl : crime_low_bps.val = lowOf i1 := by
    rw [crime_low_bps_post]; exact low_get i1 i3 (cast_idx i1 i2 i3 i2_post i3_post) _
  have ch : crime_high_bps.val = highOf i4 := by
    rw [crime_high_bps_post]; exact high_get i4 i6 (cast_idx i4 i5 i6 i5_post i6_post) _
  have fl : fraud_low_bps.val = lowOf i7 := by
    rw [fraud_low_bps_post]; exact low_get i7 i9 (cast_idx i7 i8 i9 i8_post i9_post) _
  have fh : fraud_high_bps.val = highOf i10 := by
    rw [fraud_high_bps_post]; exact high_get i10 i12 (cast_idx i10 i11 i12 i11_post i12_post) _
  subst e0 e1 e2 e3 e4
  have hthr : (v.val[0]! < helpers.tax_derivation.FLIP_THRESHOLD) ↔ (v.val[0]!).val < 192 := by
    simp [helpers.tax_derivation.FLIP_THRESHOLD]
  by_cases hf : (v.val[0]!).val < 192
  · have hf' := hthr.2 hf
    simp only [hf', ite_true, opposite_spec, bind_ok]
    cases hc : opp cur <;> simp only [WP.spec_ok, RatesOK, hf, ite_true, hc] <;> simp_all
  · have hf' : ¬ (v.val[0]! < helpers.tax_derivation.FLIP_THRESHOLD) := fun h => hf (hthr.1 h)
    simp only [hf', ite_false, bind_ok]
    cases cur <;> simp only [WP.spec_ok, RatesOK, hf, ite_false] <;> simp_all

def IsLow (x : U16) : Prop := x.val = 100 ∨ x.val = 200 ∨ x.val = 300 ∨ x.val = 400
def IsHigh (x : U16) : Prop := x.val = 1100 ∨ x.val = 1200 ∨ x.val = 1300 ∨ x.val = 1400

theorem lowOf_cases (b : U8) : lowOf b = 100 ∨ lowOf b = 200 ∨ lowOf b = 300 ∨ lowOf b = 400 := by
  unfold lowOf; omega
theorem highOf_cases (b : U8) :
    highOf b = 1100 ∨ highOf b = 1200 ∨ highOf b = 1300 ∨ highOf b = 1400 := by
  unfold highOf; omega

/-- Target 31: for every VRF output and either prior cheap side, each token gets exactly one LOW
    rate (100-400 bps) and one HIGH rate (1100-1400 bps); the cheap token is LOW buy / HIGH sell
    and the other token is HIGH buy / LOW sell. Never fails. -/
theorem one_low_one_high (v : Array U8 32#usize) (cur : state.enums.Token) :
    helpers.tax_derivation.derive_taxes v cur ⦃ cfg =>
      (cfg.cheap_side = .Crime →
        IsLow cfg.crime_buy_tax_bps ∧ IsHigh cfg.crime_sell_tax_bps ∧
        IsHigh cfg.fraud_buy_tax_bps ∧ IsLow cfg.fraud_sell_tax_bps) ∧
      (cfg.cheap_side = .Fraud →
        IsLow cfg.fraud_buy_tax_bps ∧ IsHigh cfg.fraud_sell_tax_bps ∧
        IsHigh cfg.crime_buy_tax_bps ∧ IsLow cfg.crime_sell_tax_bps) ⦄ := by
  apply WP.spec_mono (derive_taxes_spec v cur)
  intro cfg ⟨_, hc, hf⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, b, c, d⟩ := hc h
    unfold IsLow IsHigh
    rw [a, b, c, d]
    exact ⟨lowOf_cases _, highOf_cases _, highOf_cases _, lowOf_cases _⟩
  · obtain ⟨a, b, c, d⟩ := hf h
    unfold IsLow IsHigh
    rw [a, b, c, d]
    exact ⟨lowOf_cases _, highOf_cases _, highOf_cases _, lowOf_cases _⟩

/-- Target 33: round-trip tax sums, for every VRF output.
    Same token (buy + sell): 1200-1800 bps. Cross-token cheap route (buy the cheap token, sell the
    other): 200-800 bps. Cross-token expensive route (buy the expensive token, sell the cheap
    one): 2200-2800 bps. -/
theorem tax_sums (v : Array U8 32#usize) (cur : state.enums.Token) :
    helpers.tax_derivation.derive_taxes v cur ⦃ cfg =>
      let cb := cfg.crime_buy_tax_bps.val; let cs := cfg.crime_sell_tax_bps.val
      let fb := cfg.fraud_buy_tax_bps.val; let fs := cfg.fraud_sell_tax_bps.val
      (1200 ≤ cb + cs ∧ cb + cs ≤ 1800) ∧ (1200 ≤ fb + fs ∧ fb + fs ≤ 1800) ∧
      (cfg.cheap_side = .Crime →
        (200 ≤ cb + fs ∧ cb + fs ≤ 800) ∧ (2200 ≤ fb + cs ∧ fb + cs ≤ 2800)) ∧
      (cfg.cheap_side = .Fraud →
        (200 ≤ fb + cs ∧ fb + cs ≤ 800) ∧ (2200 ≤ cb + fs ∧ cb + fs ≤ 2800)) ⦄ := by
  apply WP.spec_mono (one_low_one_high v cur)
  intro cfg ⟨hc, hf⟩
  unfold IsLow IsHigh at hc hf
  cases h : cfg.cheap_side
  · obtain ⟨a, b, c, d⟩ := hc h
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, fun _ => ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, fun h' => by simp at h'⟩
  · obtain ⟨a, b, c, d⟩ := hf h
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, fun h' => by simp at h', fun _ => ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩

/-! ## Target 53: the Carnage decision is total -/

/-- With nothing held, the action is always None; with holdings it is never None
    (Sell exactly when byte 6 < 5, else Burn). Never fails. -/
theorem carnage_action_spec (v : Array U8 32#usize) (h : Bool) :
    helpers.carnage.get_carnage_action v h ⦃ a =>
      (a = .None ↔ h = false) ∧ (h = true → (a = .Sell ↔ (v.val[6]!).val < 5)) ⦄ := by
  unfold helpers.carnage.get_carnage_action
  have hlen : v.val.length = 32 := by have := v.property; simpa using this
  cases h
  · simp [WP.spec_ok]
  · simp only [ite_true]
    step* <;> simp_all [WP.spec_ok, constants.CARNAGE_SELL_THRESHOLD, hlen]

/-- The target depends only on byte 7 (it takes no holdings input): CRIME iff byte 7 < 128. -/
theorem carnage_target_spec (v : Array U8 32#usize) :
    helpers.carnage.get_carnage_target v ⦃ t => (t = .Crime ↔ (v.val[7]!).val < 128) ⦄ := by
  unfold helpers.carnage.get_carnage_target
  have hlen : v.val.length = 32 := by have := v.property; simpa using this
  step* <;> simp_all [WP.spec_ok, hlen]

/-- Carnage triggers exactly when byte 5 < 11 (11/256 of outputs). -/
theorem carnage_trigger_spec (v : Array U8 32#usize) :
    helpers.carnage.is_carnage_triggered v ⦃ b => (b = true ↔ (v.val[5]!).val < 11) ⦄ := by
  unfold helpers.carnage.is_carnage_triggered
  have hlen : v.val.length = 32 := by have := v.property; simpa using this
  step*
  simp_all [WP.spec_ok, constants.CARNAGE_TRIGGER_THRESHOLD, hlen]

/-- The Carnage lock window is shorter than the Carnage deadline (live constants: 50 < 300). -/
theorem lock_lt_deadline :
    constants.CARNAGE_LOCK_SLOTS.val < constants.CARNAGE_DEADLINE_SLOTS.val := by
  simp [constants.CARNAGE_LOCK_SLOTS, constants.CARNAGE_DEADLINE_SLOTS]

end FffProofs.Epoch

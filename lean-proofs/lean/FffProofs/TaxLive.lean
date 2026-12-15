/- Tax batch, live-code half: machine-translated from the pinned Tax files (lean/FffTax).
   Rust (09fa2c6fc): programs/tax-program/src/state/epoch_state_reader.rs:124-131 (`get_tax_bps`),
   helpers/faction_pool_reader.rs:29-60 (`classify_faction_pool`, `oriented_reserves`),
   helpers/tax_math.rs:34-51 (`calculate_tax`). Fills: docs/batch-tax.md gaps X6-X10.

   Target 28 (rate set, selection by pool token and direction) and the helper half of target 23.
   The swap handlers themselves do not translate (docs/batch-tax.md, blocker B1); their gates and
   value paths are hand transcriptions in TaxLanes.lean. -/
import FffTax.Funs
import FffProofs.Spec
import FffProofs.Tax
import FffProofs.Epoch
open Aeneas Aeneas.Std Result

namespace FffProofs.TaxLive

abbrev ES := fff_tax.state.epoch_state_reader.EpochState

/-- The live rate set: the four LOW rates and the four HIGH rates (bps). -/
def LiveRate (x : U16) : Prop :=
  x.val = 100 ∨ x.val = 200 ∨ x.val = 300 ∨ x.val = 400 ∨
  x.val = 1100 ∨ x.val = 1200 ∨ x.val = 1300 ∨ x.val = 1400

/-- The four rate fields of an `EpochState` as Tax reads it. -/
def FieldsLive (es : ES) : Prop :=
  LiveRate es.crime_buy_tax_bps ∧ LiveRate es.crime_sell_tax_bps ∧
  LiveRate es.fraud_buy_tax_bps ∧ LiveRate es.fraud_sell_tax_bps

/-! ## Rate selection (`get_tax_bps`) -/

/-- **Live code.** `get_tax_bps` never fails and returns exactly the field picked by the token
    (CRIME / FRAUD) and the direction (buy / sell); nothing else is read. -/
theorem get_tax_bps_spec (es : ES) (c b : Bool) :
    fff_tax.state.epoch_state_reader.EpochState.get_tax_bps es c b =
      ok (if c then (if b then es.crime_buy_tax_bps else es.crime_sell_tax_bps)
          else (if b then es.fraud_buy_tax_bps else es.fraud_sell_tax_bps)) := by
  unfold fff_tax.state.epoch_state_reader.EpochState.get_tax_bps
  cases c <;> cases b <;> rfl

/-- If the four stored rates are live rates, every rate a taxed lane charges is one. -/
theorem get_tax_bps_live (es : ES) (h : FieldsLive es) (c b : Bool) :
    ∃ r, fff_tax.state.epoch_state_reader.EpochState.get_tax_bps es c b = ok r ∧ LiveRate r := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨_, get_tax_bps_spec es c b, ?_⟩
  cases c <;> cases b <;> simpa

/-- Genesis (initialize_epoch_state.rs:57-60, transcribed): CRIME 300 / 1400, FRAUD 1400 / 300. -/
theorem genesis_fields_live (es : ES) (h1 : es.crime_buy_tax_bps.val = 300)
    (h2 : es.crime_sell_tax_bps.val = 1400) (h3 : es.fraud_buy_tax_bps.val = 1400)
    (h4 : es.fraud_sell_tax_bps.val = 300) : FieldsLive es := by
  unfold FieldsLive LiveRate; omega

/-- **Target 28.** The only other writer of the four fields is consume_randomness.rs:234-237,
    which copies them from the live `derive_taxes` result (FffEpoch, machine-translated). For
    every VRF output, whatever Tax account carries those four values, every rate Tax charges is
    in {100, 200, 300, 400, 1100, 1200, 1300, 1400} and is the field for (token, direction).
    Named assumption T-LAYOUT: Tax's reader struct sees the bytes the Epoch program wrote (same
    field order; checked by the live round-trip test in epoch_state_reader.rs, not in Lean). -/
theorem consume_rates_live (v : Array U8 32#usize) (cur : fff_epoch.state.enums.Token) :
    fff_epoch.helpers.tax_derivation.derive_taxes v cur ⦃ cfg =>
      ∀ es : ES, es.crime_buy_tax_bps = cfg.crime_buy_tax_bps →
        es.crime_sell_tax_bps = cfg.crime_sell_tax_bps →
        es.fraud_buy_tax_bps = cfg.fraud_buy_tax_bps →
        es.fraud_sell_tax_bps = cfg.fraud_sell_tax_bps →
        FieldsLive es ∧ ∀ c b, ∃ r,
          fff_tax.state.epoch_state_reader.EpochState.get_tax_bps es c b = ok r ∧ LiveRate r ⦄ := by
  apply WP.spec_mono (FffProofs.Epoch.one_low_one_high v cur)
  intro cfg ⟨hc, hf⟩ es e1 e2 e3 e4
  have hl : FieldsLive es := by
    unfold FieldsLive LiveRate
    unfold FffProofs.Epoch.IsLow FffProofs.Epoch.IsHigh at hc hf
    rw [e1, e2, e3, e4]
    cases h : cfg.cheap_side
    · obtain ⟨a, b, c, d⟩ := hc h; omega
    · obtain ⟨a, b, c, d⟩ := hf h; omega
  exact ⟨hl, get_tax_bps_live es hl⟩

/-! ## Pool classification (`classify_faction_pool`) -/

abbrev PK := fff_tax.anchor_lang.Pubkey

theorem pk_eq (a b : PK) :
    fff_tax.anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq a b = ok (decide (a = b)) := rfl

/-- **Live code.** When classification succeeds with `(faction_is_a, is_crime)`, the faction-side
    mint IS the CRIME mint when `is_crime` and the FRAUD mint otherwise, and the other side is
    neither. So the token whose rate is charged is fixed by the pool's own mints. -/
theorem classify_ok_spec (ma mb crime fraud : PK) (fa ic : Bool)
    (h : fff_tax.helpers.faction_pool_reader.classify_faction_pool ma mb crime fraud =
      ok (.Ok (fa, ic))) :
    (if fa then ma else mb) = (if ic then crime else fraud) ∧
    (if fa then mb else ma) ≠ crime ∧ (if fa then mb else ma) ≠ fraud := by
  unfold fff_tax.helpers.faction_pool_reader.classify_faction_pool at h
  simp only [pk_eq, bind_ok] at h
  by_cases h1 : ma = crime <;> by_cases h2 : ma = fraud <;> by_cases h3 : mb = crime <;>
    by_cases h4 : mb = fraud <;>
    simp_all [fff_tax.anchor_lang.error.Error.Insts.CoreConvertFromTaxError.from]

/-- Classification never accepts a pool with no faction mint, or with one on both sides. -/
theorem classify_rejects (ma mb crime fraud : PK)
    (h : (ma ≠ crime ∧ ma ≠ fraud ∧ mb ≠ crime ∧ mb ≠ fraud) ∨
         ((ma = crime ∨ ma = fraud) ∧ (mb = crime ∨ mb = fraud))) :
    ∃ e, fff_tax.helpers.faction_pool_reader.classify_faction_pool ma mb crime fraud =
      ok (.Err e) := by
  unfold fff_tax.helpers.faction_pool_reader.classify_faction_pool
  simp only [pk_eq, bind_ok]
  by_cases h1 : ma = crime <;> by_cases h2 : ma = fraud <;> by_cases h3 : mb = crime <;>
    by_cases h4 : mb = fraud <;>
    simp_all [fff_tax.anchor_lang.error.Error.Insts.CoreConvertFromTaxError.from]

/-! ## The tax amount (`calculate_tax`) -/

/-- The Tax model's `calculate_tax` is, definitionally, the FffPure one (same pinned
    tax_math.rs, same fills), so the FffPure specs apply. -/
theorem calculate_tax_same (a : U64) (bps : U16) :
    fff_tax.helpers.tax_math.calculate_tax a bps = fff_pure.tax_math.calculate_tax a bps := rfl

theorem LiveRate.lt (x : U16) (h : LiveRate x) : x.val < 10000 := by unfold LiveRate at h; omega

/-- **Target 23, helper half, at live rates.** For every live rate and every u64 amount ≥ 1, the
    tax is computed (never `None`) as floor(amount × bps / 10000), and amount − tax ≥ 1. -/
theorem live_after_tax_pos (a : U64) (bps : U16) (hb : LiveRate bps) (ha : 1 ≤ a.val) :
    ∃ t : U64, fff_tax.helpers.tax_math.calculate_tax a bps = ok (some t) ∧
      t.val = a.val * bps.val / 10000 ∧ t.val ≤ a.val ∧ 1 ≤ a.val - t.val := by
  obtain ⟨t, h, hv⟩ := FffProofs.calculate_tax_spec a bps (by have := hb.lt; omega)
  refine ⟨t, by rw [calculate_tax_same]; exact h, hv, ?_, ?_⟩
  · have hb2 := hb.lt; rw [hv]; apply Nat.div_le_of_le_mul; nlinarith
  · have := FffProofs.after_tax_pos a bps hb.lt ha t h; omega

end FffProofs.TaxLive

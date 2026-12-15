/- Target 10 (and 26): the tax split always succeeds and its three parts add up exactly.

   Rust: programs/tax-program/src/helpers/tax_math.rs, `split_distribution` (commit 09fa2c6fc).
   For EVERY u64 `total_tax` (no assumptions), the function returns `Some((staking, carnage,
   treasury))`, never `None`, and staking + carnage + treasury = total_tax. No lamport is created
   or lost by the split. -/
import FffProofs.Lemmas
open Aeneas Aeneas.Std Result fff_pure

namespace FffProofs

/-- Exactly what the split returns, for every u64. -/
theorem split_spec (total : U64) :
    ∃ s c t : U64,
      tax_math.split_distribution total = ok (some (s, c, t)) ∧
      (total.val < 4 → s.val = total.val ∧ c.val = 0 ∧ t.val = 0) ∧
      (4 ≤ total.val → s.val = total.val * 7100 / 10000 ∧ c.val = total.val * 2400 / 10000 ∧
        t.val = total.val - s.val - c.val) := by
  have hmax : total.val ≤ 18446744073709551615 := by
    have := total.hmax; simp [UScalarTy.numBits] at this; omega
  unfold tax_math.split_distribution
  by_cases h4 : total < 4#u64
  · have h4' : total.val < 4 := by simpa using h4
    exact ⟨total, 0#u64, 0#u64, by simp [h4], fun _ => by simp, fun h => by omega⟩
  · simp only [h4, ite_false, lift, bind_ok]
    have h4' : 4 ≤ total.val := by
      have : ¬ total.val < 4 := by simpa using h4
      omega
    have hT : (UScalar.cast .U128 total).val = total.val := U64.cast_U128_val_eq total
    have hS : tax_math.split_distribution.STAKING_BPS.val = 7100 := by
      simp [tax_math.split_distribution.STAKING_BPS]
    have hC : tax_math.split_distribution.CARNAGE_BPS.val = 2400 := by
      simp [tax_math.split_distribution.CARNAGE_BPS]
    have hD : tax_math.split_distribution.BPS_DENOM.val = 10000 := by
      simp [tax_math.split_distribution.BPS_DENOM]
    -- staking = floor(total * 7100 / 10000)
    obtain ⟨m1, hm1, hm1v⟩ := U128.checked_mul_of_le (UScalar.cast .U128 total)
      tax_math.split_distribution.STAKING_BPS (by rw [hT, hS, U128.max_eq]; omega)
    obtain ⟨d1, hd1, hd1v⟩ := U128.checked_div_of_ne m1
      tax_math.split_distribution.BPS_DENOM (by rw [hD]; omega)
    have hd1' : d1.val = total.val * 7100 / 10000 := by rw [hd1v, hm1v, hT, hS, hD]
    have hd1le : d1.val ≤ U64.max := by rw [hd1', U64.max_eq]; omega
    -- carnage = floor(total * 2400 / 10000)
    obtain ⟨m2, hm2, hm2v⟩ := U128.checked_mul_of_le (UScalar.cast .U128 total)
      tax_math.split_distribution.CARNAGE_BPS (by rw [hT, hC, U128.max_eq]; omega)
    obtain ⟨d2, hd2, hd2v⟩ := U128.checked_div_of_ne m2
      tax_math.split_distribution.BPS_DENOM (by rw [hD]; omega)
    have hd2' : d2.val = total.val * 2400 / 10000 := by rw [hd2v, hm2v, hT, hC, hD]
    have hd2le : d2.val ≤ U64.max := by rw [hd2', U64.max_eq]; omega
    have hs : (UScalar.cast .U64 d1).val = total.val * 7100 / 10000 := by
      rw [cast_U64_val_of_le d1 hd1le, hd1']
    have hc : (UScalar.cast .U64 d2).val = total.val * 2400 / 10000 := by
      rw [cast_U64_val_of_le d2 hd2le, hd2']
    -- treasury = total - staking - carnage (never underflows)
    obtain ⟨t1, ht1, ht1v⟩ := U64.checked_sub_of_le total (UScalar.cast .U64 d1)
      (by rw [hs]; omega)
    obtain ⟨t2, ht2, ht2v⟩ := U64.checked_sub_of_le t1 (UScalar.cast .U64 d2)
      (by rw [hc, ht1v, hs]; omega)
    refine ⟨UScalar.cast .U64 d1, UScalar.cast .U64 d2, t2, ?_, ?_⟩
    · simp only [hm1, hd1, hm2, hd2, try_from_eq_of_le d1 hd1le, try_from_eq_of_le d2 hd2le,
        ht1, ht2, branch_some, bind_ok, result_ok_Ok]
    · exact ⟨fun h => by omega, fun _ => ⟨hs, hc, by rw [ht2v, ht1v]⟩⟩

/-- Targets 10 and 26: the split never fails and the three parts add up to the tax exactly. -/
theorem split_distribution_sums (total : U64) :
    ∃ s c t : U64,
      tax_math.split_distribution total = ok (some (s, c, t)) ∧
      s.val + c.val + t.val = total.val := by
  obtain ⟨s, c, t, h, hsmall, hbig⟩ := split_spec total
  refine ⟨s, c, t, h, ?_⟩
  by_cases h4 : total.val < 4
  · obtain ⟨a, b, d⟩ := hsmall h4; omega
  · obtain ⟨a, b, d⟩ := hbig (by omega)
    have : total.val * 7100 / 10000 + total.val * 2400 / 10000 ≤ total.val := by omega
    omega

/-- Target 25: for tax ≥ 4, treasury is at least 5% and below 5% + 2 lamports; staking ≤ 71%;
    Carnage ≤ 24%. And staking > 0 whenever tax > 0 (so `deposit_rewards`' "amount > 0" check
    can never revert a swap). Stated multiplied out: 100 × part vs pct × tax. -/
theorem split_bounds (total : U64) (s c t : U64)
    (h : tax_math.split_distribution total = ok (some (s, c, t))) :
    (4 ≤ total.val →
      5 * total.val ≤ 100 * t.val ∧ 100 * t.val < 5 * total.val + 200 ∧
      100 * s.val ≤ 71 * total.val ∧ 100 * c.val ≤ 24 * total.val) ∧
    (0 < total.val → 0 < s.val) := by
  obtain ⟨s', c', t', h', hsmall, hbig⟩ := split_spec total
  rw [h'] at h
  have := Result.ok_injective h
  simp only [Option.some.injEq, Prod.mk.injEq] at this
  obtain ⟨rfl, rfl, rfl⟩ := this
  constructor
  · intro h4
    obtain ⟨a, b, d⟩ := hbig h4
    omega
  · intro hpos
    by_cases h4 : total.val < 4
    · obtain ⟨a, _, _⟩ := hsmall h4; omega
    · obtain ⟨a, _, _⟩ := hbig (by omega); omega

/-- Per-swap rounding (any tax): staking and Carnage each lose less than 1 lamport against their
    exact 71% / 24%, and treasury gains less than 2 lamports against its exact 5%. -/
theorem split_rounding (total : U64) (s c t : U64)
    (h : tax_math.split_distribution total = ok (some (s, c, t))) :
    71 * total.val < 100 * s.val + 100 ∧ 24 * total.val < 100 * c.val + 100 ∧
    100 * t.val < 5 * total.val + 200 := by
  obtain ⟨s', c', t', h', hsmall, hbig⟩ := split_spec total
  rw [h'] at h
  have := Result.ok_injective h
  simp only [Option.some.injEq, Prod.mk.injEq] at this
  obtain ⟨rfl, rfl, rfl⟩ := this
  by_cases h4 : total.val < 4
  · obtain ⟨a, b, d⟩ := hsmall h4; omega
  · obtain ⟨a, b, d⟩ := hbig (by omega); omega

/-- Target 27: over any n ≥ 1 swaps, rounding moves less than 2n lamports toward the treasury and
    takes less than n lamports from staking and less than n from Carnage (against exact
    71/24/5 of the summed tax). `outs` are the split results, swap by swap. -/
theorem split_rounding_many :
    ∀ (taxes : List U64) (outs : List (U64 × U64 × U64)),
      List.Forall₂ (fun x o => tax_math.split_distribution x = ok (some o)) taxes outs →
      taxes ≠ [] →
      71 * (taxes.map (·.val)).sum < 100 * (outs.map (·.1.val)).sum + 100 * taxes.length ∧
      24 * (taxes.map (·.val)).sum < 100 * (outs.map (·.2.1.val)).sum + 100 * taxes.length ∧
      100 * (outs.map (·.2.2.val)).sum < 5 * (taxes.map (·.val)).sum + 200 * taxes.length := by
  intro taxes outs hf
  induction hf with
  | nil => intro h; exact absurd rfl h
  | @cons x o xs os hxo _ ih =>
    intro _
    obtain ⟨s, c, t⟩ := o
    have hx := split_rounding x s c t hxo
    by_cases hnil : xs = []
    · subst hnil
      cases ‹List.Forall₂ _ [] os›
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
        List.length_nil]
      omega
    · have := ih hnil
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

end FffProofs

/- The spec layer: what each live helper returns, as an exact formula on natural numbers, for
   EVERY input. All later theorems are pure maths about these formulas.
   Rust (commit 09fa2c6fc): amm/helpers/math.rs, tax/helpers/tax_math.rs. -/
import FffProofs.Lemmas
open Aeneas Aeneas.Std Result fff_pure

namespace FffProofs

theorem U64.val_le_max (x : U64) : x.val ≤ 18446744073709551615 := by
  have := x.hmax; simp [UScalarTy.numBits] at this; omega

theorem U16.val_le_max (x : U16) : x.val ≤ 65535 := by
  have := x.hmax; simp [UScalarTy.numBits] at this; omega

/-! ## `calculate_effective_input` (AMM LP fee) -/

/-- With fee ≤ 10000 bps it returns `Some(floor(amount × (10000 − fee) / 10000))`. -/
theorem effective_input_spec (a : U64) (fee : U16) (hf : fee.val ≤ 10000) :
    ∃ e : U128, amm_math.calculate_effective_input a fee = ok (some e) ∧
      e.val = a.val * (10000 - fee.val) / 10000 := by
  have ha := U64.val_le_max a
  have hA : (UScalar.cast .U128 a).val = a.val := U64.cast_U128_val_eq _
  have hF : (UScalar.cast .U128 fee).val = fee.val := U16.cast_U128_val_eq _
  have h10k : (10000#u128 : U128).val = 10000 := by simp
  obtain ⟨f, hfs, hfv⟩ := U128.checked_sub_of_le 10000#u128 (UScalar.cast .U128 fee)
    (by rw [hF, h10k]; exact hf)
  rw [hF, h10k] at hfv
  obtain ⟨m, hm, hmv⟩ := U128.checked_mul_of_le (UScalar.cast .U128 a) f
    (by rw [hA, hfv, U128.max_eq]
        exact (Nat.mul_le_mul ha (Nat.sub_le 10000 fee.val)).trans (by norm_num))
  obtain ⟨d, hd, hdv⟩ := U128.checked_div_of_ne m 10000#u128 (by rw [h10k]; omega)
  refine ⟨d, ?_, by rw [hdv, hmv, hA, hfv, h10k]⟩
  unfold amm_math.calculate_effective_input
  simp only [lift, bind_ok, hfs, hm, hd, branch_some]

/-- With fee > 10000 bps it returns `None`. -/
theorem effective_input_none (a : U64) (fee : U16) (hf : 10000 < fee.val) :
    amm_math.calculate_effective_input a fee = ok none := by
  have hF : (UScalar.cast .U128 fee).val = fee.val := U16.cast_U128_val_eq _
  have hn : U128.checked_sub 10000#u128 (UScalar.cast .U128 fee) = none := by
    have := U128.checked_sub_bv_spec 10000#u128 (UScalar.cast .U128 fee)
    split at this
    · rw [hF] at this; simp at this; omega
    · assumption
  unfold amm_math.calculate_effective_input
  simp only [lift, bind_ok, hn, branch_none, from_residual_eq]

/-! ## `calculate_swap_output` (constant product) -/

/-- For any effective input that fits in a u64 (which `calculate_effective_input` guarantees):
    it returns `Some(floor(reserve_out × e / (reserve_in + e)))` unless reserve_in + e = 0. -/
theorem swap_output_spec (r_in r_out : U64) (e : U128) (he : e.val ≤ 18446744073709551615)
    (hd : r_in.val + e.val ≠ 0) :
    ∃ q : U64, amm_math.calculate_swap_output r_in r_out e = ok (some q) ∧
      q.val = r_out.val * e.val / (r_in.val + e.val) := by
  have b1 := U64.val_le_max r_in; have b2 := U64.val_le_max r_out
  have hI : (UScalar.cast .U128 r_in).val = r_in.val := U64.cast_U128_val_eq _
  have hO : (UScalar.cast .U128 r_out).val = r_out.val := U64.cast_U128_val_eq _
  obtain ⟨n, hn, hnv⟩ := U128.checked_mul_of_le (UScalar.cast .U128 r_out) e
    (by rw [hO, U128.max_eq]; nlinarith)
  obtain ⟨s, hs, hsv⟩ := U128.checked_add_of_le (UScalar.cast .U128 r_in) e
    (by rw [hI, U128.max_eq]; omega)
  rw [hI] at hsv; rw [hO] at hnv
  have hs0 : s ≠ 0#u128 := by
    intro h; rw [h] at hsv; simp at hsv; omega
  obtain ⟨q, hq, hqv⟩ := U128.checked_div_of_ne n s (by rw [hsv]; exact hd)
  have hqv' : q.val = r_out.val * e.val / (r_in.val + e.val) := by rw [hqv, hnv, hsv]
  have hqle : q.val ≤ U64.max := by
    rw [hqv', U64.max_eq]
    apply le_trans (Nat.div_le_of_le_mul (k := r_in.val + e.val) (n := r_out.val) (by nlinarith))
    exact b2
  refine ⟨UScalar.cast .U64 q, ?_, by rw [cast_U64_val_of_le q hqle, hqv']⟩
  unfold amm_math.calculate_swap_output
  simp only [lift, bind_ok, hn, hs, hs0, ite_false, hq, branch_some,
    try_from_eq_of_le q hqle, result_ok_Ok]

/-- …and `None` exactly when reserve_in + e = 0. -/
theorem swap_output_none (r_in r_out : U64) (e : U128) (hd : r_in.val + e.val = 0) :
    amm_math.calculate_swap_output r_in r_out e = ok none := by
  have hI : (UScalar.cast .U128 r_in).val = r_in.val := U64.cast_U128_val_eq _
  have hO : (UScalar.cast .U128 r_out).val = r_out.val := U64.cast_U128_val_eq _
  have he0 : e.val = 0 := by omega
  obtain ⟨n, hn, _⟩ := U128.checked_mul_of_le (UScalar.cast .U128 r_out) e
    (by rw [he0]; simp)
  obtain ⟨s, hs, hsv⟩ := U128.checked_add_of_le (UScalar.cast .U128 r_in) e
    (by rw [hI, he0, U128.max_eq]; omega)
  have hs0 : s = 0#u128 := UScalar.eq_of_val_eq (by rw [hsv, hI]; simp; omega)
  unfold amm_math.calculate_swap_output
  simp only [lift, bind_ok, hn, hs, hs0, branch_some, ite_true]

/-! ## `calculate_tax` -/

/-- With bps ≤ 10000 it returns `Some(floor(amount × bps / 10000))`. -/
theorem calculate_tax_spec (a : U64) (bps : U16) (hb : bps.val ≤ 10000) :
    ∃ t : U64, tax_math.calculate_tax a bps = ok (some t) ∧
      t.val = a.val * bps.val / 10000 := by
  have ha := U64.val_le_max a
  have hA : (UScalar.cast .U128 a).val = a.val := U64.cast_U128_val_eq _
  have hB : (UScalar.cast .U128 bps).val = bps.val := U16.cast_U128_val_eq _
  have h10k : (10000#u128 : U128).val = 10000 := by simp
  have hgt : ¬ (bps > 10000#u16) := by simp; omega
  obtain ⟨m, hm, hmv⟩ := U128.checked_mul_of_le (UScalar.cast .U128 a) (UScalar.cast .U128 bps)
    (by rw [hA, hB, U128.max_eq]; nlinarith)
  obtain ⟨d, hd, hdv⟩ := U128.checked_div_of_ne m 10000#u128 (by rw [h10k]; omega)
  have hdv' : d.val = a.val * bps.val / 10000 := by rw [hdv, hmv, hA, hB, h10k]
  have hdle : d.val ≤ U64.max := by
    rw [hdv', U64.max_eq]
    apply le_trans (Nat.div_le_of_le_mul (k := 10000) (n := a.val) (by nlinarith)); exact ha
  refine ⟨UScalar.cast .U64 d, ?_, by rw [cast_U64_val_of_le d hdle, hdv']⟩
  unfold tax_math.calculate_tax
  simp only [hgt, ite_false, lift, bind_ok, hm, hd, branch_some, try_from_eq_of_le d hdle,
    result_ok_Ok]

/-- With bps > 10000 it returns `None`. -/
theorem calculate_tax_none (a : U64) (bps : U16) (hb : 10000 < bps.val) :
    tax_math.calculate_tax a bps = ok none := by
  have hgt : bps > 10000#u16 := by simp; omega
  unfold tax_math.calculate_tax
  simp only [hgt, ite_true]

end FffProofs

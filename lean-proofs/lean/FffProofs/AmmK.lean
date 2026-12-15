/- Target 16: a swap never lowers the pool's k = reserve_in * reserve_out.

   Rust: programs/amm/src/helpers/math.rs (commit 09fa2c6fc), `calculate_effective_input`,
   `calculate_swap_output`, `verify_k_invariant`. The swap handler (swap_sol_pool.rs:169-179)
   then sets reserve_in += amount_in (the FULL input, fee included) and
   reserve_out -= amount_out. This file proves, for EVERY input (no assumptions on reserves,
   amounts or fee), that whenever both helpers return `Some`:
     * amount_out ≤ reserve_out (the pool can never pay out more than it holds), and
     * reserve_in * reserve_out ≤ (reserve_in + amount_in) * (reserve_out - amount_out).
   It also proves the on-chain `verify_k_invariant` check therefore always passes. -/
import FffProofs.Lemmas
import Mathlib.Tactic.Linarith
open Aeneas Aeneas.Std Result fff_pure

namespace FffProofs

/-! ## The pure arithmetic fact, on natural numbers -/

theorem k_math (rIn rOut e a : Nat) (hea : e ≤ a) (hD : rIn + e ≠ 0) :
    rOut * e / (rIn + e) ≤ rOut ∧
    rIn * rOut ≤ (rIn + a) * (rOut - rOut * e / (rIn + e)) := by
  have hpos : 0 < rIn + e := Nat.pos_of_ne_zero hD
  set q := rOut * e / (rIn + e) with hqdef
  have hq : q * (rIn + e) ≤ rOut * e := Nat.div_mul_le_self _ _
  have hqR : q ≤ rOut := by
    apply Nat.div_le_of_le_mul
    nlinarith
  refine ⟨hqR, ?_⟩
  zify [hqR]
  have h1 : (0 : ℤ) ≤ (a : ℤ) - e := by omega
  have h2 : (0 : ℤ) ≤ (rOut : ℤ) - q := by omega
  have hq' : (q : ℤ) * (rIn + e) ≤ rOut * e := by exact_mod_cast hq
  nlinarith [mul_nonneg h1 h2]

/-! ## What the two helpers return, in plain numbers -/

theorem effective_input_val (amount_in : U64) (fee : U16) (eff : U128)
    (h : amm_math.calculate_effective_input amount_in fee = ok (some eff)) :
    eff.val ≤ amount_in.val := by
  unfold amm_math.calculate_effective_input at h
  simp only [lift, bind_ok] at h
  cases h1 : U128.checked_sub 10000#u128 (UScalar.cast .U128 fee) with
  | none => simp [h1, Result.ok.injEq] at h
  | some f =>
    obtain ⟨hle, hf⟩ := U128.checked_sub_some _ _ _ h1
    cases h2 : U128.checked_mul (UScalar.cast .U128 amount_in) f with
    | none => simp [h1, h2, Result.ok.injEq] at h
    | some m =>
      have hm := U128.checked_mul_some _ _ _ h2
      simp only [h1, h2, branch_some, bind_ok, Result.ok.injEq] at h
      have hd := U128.checked_div_some _ _ _ h
      have hA : (UScalar.cast .U128 amount_in).val = amount_in.val := U64.cast_U128_val_eq _
      have h10k : (10000#u128 : U128).val = 10000 := by simp
      rw [hd, hm, hA, h10k]
      rw [h10k] at hf
      apply Nat.div_le_of_le_mul
      have : f.val ≤ 10000 := by omega
      nlinarith

theorem swap_output_val (r_in r_out : U64) (eff : U128) (out : U64)
    (h : amm_math.calculate_swap_output r_in r_out eff = ok (some out)) :
    r_in.val + eff.val ≠ 0 ∧ out.val = r_out.val * eff.val / (r_in.val + eff.val) := by
  unfold amm_math.calculate_swap_output at h
  simp only [lift, bind_ok] at h
  have hI : (UScalar.cast .U128 r_in).val = r_in.val := U64.cast_U128_val_eq _
  have hO : (UScalar.cast .U128 r_out).val = r_out.val := U64.cast_U128_val_eq _
  cases h1 : U128.checked_mul (UScalar.cast .U128 r_out) eff with
  | none => simp [h1, Result.ok.injEq] at h
  | some n =>
    have hn := U128.checked_mul_some _ _ _ h1
    cases h2 : U128.checked_add (UScalar.cast .U128 r_in) eff with
    | none => simp [h1, h2, Result.ok.injEq] at h
    | some d =>
      have hd := U128.checked_add_some _ _ _ h2
      simp only [h1, h2, branch_some, bind_ok] at h
      by_cases hz : d = 0#u128
      · simp [hz, Result.ok.injEq] at h
      · have hdv : d.val ≠ 0 := by
          intro h0; apply hz
          exact UScalar.eq_of_val_eq (by simpa using h0)
        simp only [hz, ite_false] at h
        obtain ⟨q, hq, hqv⟩ := U128.checked_div_of_ne n d hdv
        simp only [hq, branch_some, bind_ok] at h
        rw [hI, hO] at *
        refine ⟨by rw [← hd]; exact hdv, ?_⟩
        by_cases hle : q.val ≤ U64.max
        · rw [try_from_eq_of_le q hle] at h
          simp only [bind_ok, result_ok_Ok, Result.ok.injEq, Option.some.injEq] at h
          rw [← h, cast_U64_val_of_le q hle, hqv, hn, hd]
        · simp [U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
            core.num.tryFromUScalar, hle, Result.ok.injEq] at h

/-! ## Target 16 -/

/-- A swap never lowers k, and never pays out more than the pool holds. No hypotheses on the
    inputs: any amount, any fee (including fee_bps > 10000, which the helper rejects), any
    reserves. -/
theorem swap_k_never_decreases (amount_in r_in r_out : U64) (fee : U16) (eff : U128) (out : U64)
    (he : amm_math.calculate_effective_input amount_in fee = ok (some eff))
    (ho : amm_math.calculate_swap_output r_in r_out eff = ok (some out)) :
    out.val ≤ r_out.val ∧
    r_in.val * r_out.val ≤ (r_in.val + amount_in.val) * (r_out.val - out.val) := by
  have hea := effective_input_val amount_in fee eff he
  obtain ⟨hD, hout⟩ := swap_output_val r_in r_out eff out ho
  rw [hout]
  exact k_math r_in.val r_out.val eff.val amount_in.val hea hD

/-- The on-chain check `verify_k_invariant` therefore always passes for the reserves the handler
    writes (whenever the handler's own `reserve_in + amount_in` fits in a u64). -/
theorem verify_k_invariant_passes (amount_in r_in r_out : U64) (fee : U16) (eff : U128)
    (out r_in' r_out' : U64)
    (he : amm_math.calculate_effective_input amount_in fee = ok (some eff))
    (ho : amm_math.calculate_swap_output r_in r_out eff = ok (some out))
    (hin : r_in'.val = r_in.val + amount_in.val)
    (hout : r_out'.val = r_out.val - out.val) :
    amm_math.verify_k_invariant r_in r_out r_in' r_out' = ok (some true) := by
  obtain ⟨_, hk⟩ := swap_k_never_decreases amount_in r_in r_out fee eff out he ho
  have b1 := r_in.hmax; have b2 := r_out.hmax; have b3 := r_in'.hmax; have b4 := r_out'.hmax
  simp only [UScalarTy.numBits] at b1 b2 b3 b4
  have hI := U64.cast_U128_val_eq r_in; have hO := U64.cast_U128_val_eq r_out
  have hI' := U64.cast_U128_val_eq r_in'; have hO' := U64.cast_U128_val_eq r_out'
  obtain ⟨k0, hk0, hk0v⟩ := U128.checked_mul_of_le (UScalar.cast .U128 r_in)
    (UScalar.cast .U128 r_out) (by rw [hI, hO, U128.max_eq]; nlinarith)
  obtain ⟨k1, hk1, hk1v⟩ := U128.checked_mul_of_le (UScalar.cast .U128 r_in')
    (UScalar.cast .U128 r_out') (by rw [hI', hO', U128.max_eq]; nlinarith)
  unfold amm_math.verify_k_invariant
  simp only [lift, bind_ok, hk0, hk1, branch_some, Result.ok.injEq, Option.some.injEq]
  rw [hI, hO] at hk0v; rw [hI', hO'] at hk1v
  rw [hin, hout] at hk1v
  simp only [ge_iff_le, decide_eq_true_eq]
  rw [UScalar.le_equiv, hk0v, hk1v]
  exact hk

/-- Sanity (non-vacuity): the hypotheses of `swap_k_never_decreases` really can hold. A 1000/1000
    pool, swapping 100 in at a 1% fee, gives effective input 99 and output 90 (1000*99/1099). -/
theorem swap_example :
    amm_math.calculate_effective_input 100#u64 100#u16 = ok (some 99#u128) ∧
    amm_math.calculate_swap_output 1000#u64 1000#u64 99#u128 = ok (some 90#u64) := by
  constructor
  · unfold amm_math.calculate_effective_input
    obtain ⟨f, hf, hfv⟩ := U128.checked_sub_of_le 10000#u128 (UScalar.cast .U128 100#u16)
      (by simp)
    have hfv' : f.val = 9900 := by rw [hfv]; simp
    obtain ⟨m, hm, hmv⟩ := U128.checked_mul_of_le (UScalar.cast .U128 100#u64) f
      (by rw [hfv', U128.max_eq]; simp)
    have hmv' : m.val = 990000 := by rw [hmv, hfv']; simp
    obtain ⟨d, hd, hdv⟩ := U128.checked_div_of_ne m 10000#u128 (by simp)
    have hdv' : d = 99#u128 := UScalar.eq_of_val_eq (by rw [hdv, hmv']; simp)
    simp only [lift, bind_ok, hf, hm, hd, hdv', branch_some]
  · unfold amm_math.calculate_swap_output
    obtain ⟨n, hn, hnv⟩ := U128.checked_mul_of_le (UScalar.cast .U128 1000#u64) 99#u128
      (by rw [U128.max_eq]; simp)
    obtain ⟨a, ha, hav⟩ := U128.checked_add_of_le (UScalar.cast .U128 1000#u64) 99#u128
      (by rw [U128.max_eq]; simp)
    have hav' : a.val = 1099 := by rw [hav]; simp
    have ha0 : a ≠ 0#u128 := by intro h; rw [h] at hav'; simp at hav'
    obtain ⟨q, hq, hqv⟩ := U128.checked_div_of_ne n a (by rw [hav']; simp)
    have hqv' : q.val = 90 := by rw [hqv, hnv, hav']; simp
    have hqle : q.val ≤ U64.max := by rw [hqv', U64.max_eq]; simp
    have hcast : UScalar.cast .U64 q = 90#u64 :=
      UScalar.eq_of_val_eq (by rw [cast_U64_val_of_le q hqle, hqv']; simp)
    simp only [lift, bind_ok, hn, ha, ha0, ite_false, hq, branch_some,
      try_from_eq_of_le q hqle, hcast, result_ok_Ok]

end FffProofs

/- More AMM targets: 17, 18, 19, 74, 75, 76.
   Rust: programs/amm/src/helpers/math.rs (commit 09fa2c6fc). The swap handler
   (swap_sol_pool.rs:169-179) sets reserve_in += amount_in (FULL input) and
   reserve_out -= amount_out; multi-swap theorems take the updated reserves as hypotheses. -/
import FffProofs.Spec
import FffProofs.AmmK
open Aeneas Aeneas.Std Result fff_pure

namespace FffProofs

/-! ## Reading results back as numbers -/

theorem eff_val (a : U64) (fee : U16) (e : U128)
    (h : amm_math.calculate_effective_input a fee = ok (some e)) :
    fee.val ≤ 10000 ∧ e.val = a.val * (10000 - fee.val) / 10000 := by
  by_cases hf : fee.val ≤ 10000
  · obtain ⟨e', h', hv⟩ := effective_input_spec a fee hf
    rw [h'] at h
    have := Result.ok_injective h
    simp only [Option.some.injEq] at this
    subst this; exact ⟨hf, hv⟩
  · rw [effective_input_none a fee (by omega)] at h
    have := Result.ok_injective h; simp at this

/-! ## Target 74: the LP fee rounds in the pool's favour -/

/-- fee taken = amount − effective input ≥ amount × fee_bps / 10000 (stated multiplied out). -/
theorem fee_rounds_for_pool (a : U64) (fee : U16) (e : U128)
    (h : amm_math.calculate_effective_input a fee = ok (some e)) :
    e.val ≤ a.val ∧ a.val * fee.val ≤ 10000 * (a.val - e.val) := by
  obtain ⟨hf, hv⟩ := eff_val a fee e h
  have hdm : e.val * 10000 ≤ a.val * (10000 - fee.val) := by
    rw [hv]; exact Nat.div_mul_le_self _ _
  have hsplit : a.val * (10000 - fee.val) + a.val * fee.val = a.val * 10000 := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hf]
  have hle : e.val ≤ a.val := by nlinarith
  refine ⟨hle, ?_⟩
  zify [hle] at *
  nlinarith

/-! ## Target 76: the swap maths is total -/

/-- For any amount, reserves and fee ≤ 10000: the effective input is always computed (≤ amount),
    and the output is `None` exactly when reserve_in + effective input = 0; otherwise it is
    `Some(q)` with q ≤ reserve_out. No u128 product can overflow. -/
theorem swap_total (a r_in r_out : U64) (fee : U16) (hf : fee.val ≤ 10000) :
    ∃ e : U128, amm_math.calculate_effective_input a fee = ok (some e) ∧ e.val ≤ a.val ∧
      ((r_in.val + e.val = 0 ∧ amm_math.calculate_swap_output r_in r_out e = ok none) ∨
       (r_in.val + e.val ≠ 0 ∧ ∃ q : U64,
          amm_math.calculate_swap_output r_in r_out e = ok (some q) ∧ q.val ≤ r_out.val)) := by
  obtain ⟨e, he, hev⟩ := effective_input_spec a fee hf
  have hea : e.val ≤ a.val := (fee_rounds_for_pool a fee e he).1
  refine ⟨e, he, hea, ?_⟩
  by_cases hz : r_in.val + e.val = 0
  · exact Or.inl ⟨hz, swap_output_none r_in r_out e hz⟩
  · obtain ⟨q, hq, hqv⟩ := swap_output_spec r_in r_out e
      (le_trans hea (U64.val_le_max a)) hz
    refine Or.inr ⟨hz, q, hq, ?_⟩
    rw [hqv]; apply Nat.div_le_of_le_mul; nlinarith

/-! ## Target 17: a swap can never empty the output side -/

/-- If both reserves are non-zero, the output is STRICTLY less than reserve_out, so the pool
    keeps ≥ 1 raw unit on the output side (and reserve_in only grows). -/
theorem output_lt_reserve (r_in r_out : U64) (e : U128) (out : U64)
    (hin : 0 < r_in.val) (hout : 0 < r_out.val)
    (h : amm_math.calculate_swap_output r_in r_out e = ok (some out)) :
    out.val < r_out.val := by
  obtain ⟨hD, hv⟩ := swap_output_val r_in r_out e out h
  rw [hv]
  apply Nat.div_lt_of_lt_mul
  nlinarith

/-! ## Target 75: bigger trades get more, at no better average price -/

theorem out_mono (r R e1 e2 : Nat) (h12 : e1 ≤ e2) (hD : r + e1 ≠ 0) :
    R * e1 / (r + e1) ≤ R * e2 / (r + e2) := by
  set q := R * e1 / (r + e1)
  have hq : q * (r + e1) ≤ R * e1 := Nat.div_mul_le_self _ _
  have hqR : q ≤ R := Nat.div_le_of_le_mul (by nlinarith)
  apply (Nat.le_div_iff_mul_le (by omega)).2
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  nlinarith

/-- Output is non-decreasing in amount_in (same pool, same fee). -/
theorem output_monotone (a1 a2 r_in r_out : U64) (fee : U16) (e1 e2 : U128) (o1 o2 : U64)
    (h12 : a1.val ≤ a2.val)
    (he1 : amm_math.calculate_effective_input a1 fee = ok (some e1))
    (he2 : amm_math.calculate_effective_input a2 fee = ok (some e2))
    (ho1 : amm_math.calculate_swap_output r_in r_out e1 = ok (some o1))
    (ho2 : amm_math.calculate_swap_output r_in r_out e2 = ok (some o2)) :
    o1.val ≤ o2.val := by
  obtain ⟨_, hv1⟩ := eff_val a1 fee e1 he1
  obtain ⟨_, hv2⟩ := eff_val a2 fee e2 he2
  obtain ⟨hD1, hq1⟩ := swap_output_val r_in r_out e1 o1 ho1
  obtain ⟨_, hq2⟩ := swap_output_val r_in r_out e2 o2 ho2
  have he : e1.val ≤ e2.val := by
    rw [hv1, hv2]; exact Nat.div_le_div_right (Nat.mul_le_mul_right _ h12)
  rw [hq1, hq2]; exact out_mono _ _ _ _ he hD1

/-- Average price: for effective inputs e1 ≤ e2 (e2 > 0), o2 / e2 < (o1 + 1) / e1, i.e. the
    larger trade's average price is never better than the smaller's by a whole raw unit.
    Stated multiplied out: o2 × e1 < (o1 + 1) × e2. -/
theorem average_price_no_better (r_in r_out : U64) (e1 e2 : U128) (o1 o2 : U64)
    (h12 : e1.val ≤ e2.val) (hpos : 0 < e2.val)
    (ho1 : amm_math.calculate_swap_output r_in r_out e1 = ok (some o1))
    (ho2 : amm_math.calculate_swap_output r_in r_out e2 = ok (some o2)) :
    o2.val * e1.val < (o1.val + 1) * e2.val := by
  obtain ⟨hD1, hq1⟩ := swap_output_val r_in r_out e1 o1 ho1
  obtain ⟨_, hq2⟩ := swap_output_val r_in r_out e2 o2 ho2
  set r := r_in.val; set R := r_out.val
  have hb2 : o2.val * (r + e2.val) ≤ R * e2.val := by rw [hq2]; exact Nat.div_mul_le_self _ _
  have hpos1 : 0 < r + e1.val := Nat.pos_of_ne_zero hD1
  have hb1 : R * e1.val < (o1.val + 1) * (r + e1.val) := by
    have hm := Nat.mod_lt (R * e1.val) hpos1
    have hdm := Nat.div_add_mod (R * e1.val) (r + e1.val)
    rw [hq1]; nlinarith
  have key : (r + e1.val) * (o2.val * e1.val) < (r + e1.val) * ((o1.val + 1) * e2.val) := by
    have s1 : o2.val * e1.val * (r + e1.val) ≤ o2.val * e1.val * (r + e2.val) :=
      Nat.mul_le_mul_left _ (by omega)
    have s2 : o2.val * e1.val * (r + e2.val) ≤ R * e2.val * e1.val := by nlinarith
    have s3 : R * e1.val * e2.val < (o1.val + 1) * (r + e1.val) * e2.val :=
      Nat.mul_lt_mul_of_pos_right hb1 hpos
    nlinarith
  exact Nat.lt_of_mul_lt_mul_left key

/-! ## Target 18: no free money from a round trip -/

/-- Swap `a` in, then immediately swap everything received back out of the same pool (reserves as
    the handler leaves them, same fee): you never get back more than `a`. Any sizes, any fee. -/
theorem round_trip_no_profit (a r_in r_out : U64) (fee : U16) (e1 : U128) (o1 : U64)
    (he1 : amm_math.calculate_effective_input a fee = ok (some e1))
    (ho1 : amm_math.calculate_swap_output r_in r_out e1 = ok (some o1))
    (r_in' r_out' : U64) (hin : r_in'.val = r_in.val + a.val)
    (hout : r_out'.val = r_out.val - o1.val)
    (e2 : U128) (o2 : U64)
    (he2 : amm_math.calculate_effective_input o1 fee = ok (some e2))
    (ho2 : amm_math.calculate_swap_output r_out' r_in' e2 = ok (some o2)) :
    o2.val ≤ a.val := by
  obtain ⟨hR, hk⟩ := swap_k_never_decreases a r_in r_out fee e1 o1 he1 ho1
  have he2le : e2.val ≤ o1.val := (fee_rounds_for_pool o1 fee e2 he2).1
  obtain ⟨hD2, hq2⟩ := swap_output_val r_out' r_in' e2 o2 ho2
  rw [hout] at hD2; rw [hin, hout] at hq2
  set r := r_in.val; set R := r_out.val; set D := R - o1.val
  have hRD : R = D + o1.val := by omega
  have hk' : r * o1.val ≤ a.val * D := by
    rw [hRD] at hk
    nlinarith
  have hb : o2.val * (D + e2.val) ≤ (r + a.val) * e2.val := by
    rw [hq2]; exact Nat.div_mul_le_self _ _
  have hre : r * e2.val ≤ r * o1.val := Nat.mul_le_mul_left _ he2le
  by_contra hc
  rw [not_le] at hc
  have : (a.val + 1) * (D + e2.val) ≤ o2.val * (D + e2.val) := Nat.mul_le_mul_right _ hc
  have hpos : 0 < D + e2.val := Nat.pos_of_ne_zero hD2
  nlinarith

/-! ## Target 19: splitting a swap never pays more -/

/-- Swapping `a` then `b` (second swap against the reserves the first leaves) never yields more
    in total than swapping `c = a + b` at once, from the same starting pool and fee. -/
theorem split_swap_no_better (a b c r_in r_out : U64) (fee : U16) (hc : c.val = a.val + b.val)
    (ea : U128) (oa : U64)
    (hea : amm_math.calculate_effective_input a fee = ok (some ea))
    (hoa : amm_math.calculate_swap_output r_in r_out ea = ok (some oa))
    (r_in' r_out' : U64) (hin : r_in'.val = r_in.val + a.val)
    (hout : r_out'.val = r_out.val - oa.val)
    (eb : U128) (ob : U64)
    (heb : amm_math.calculate_effective_input b fee = ok (some eb))
    (hob : amm_math.calculate_swap_output r_in' r_out' eb = ok (some ob))
    (ec : U128) (oc : U64)
    (hec : amm_math.calculate_effective_input c fee = ok (some ec))
    (hoc : amm_math.calculate_swap_output r_in r_out ec = ok (some oc)) :
    oa.val + ob.val ≤ oc.val := by
  obtain ⟨_, hva⟩ := eff_val a fee ea hea
  obtain ⟨_, hvb⟩ := eff_val b fee eb heb
  obtain ⟨_, hvc⟩ := eff_val c fee ec hec
  have hxa : ea.val ≤ a.val := (fee_rounds_for_pool a fee ea hea).1
  obtain ⟨hDa, hqa⟩ := swap_output_val r_in r_out ea oa hoa
  obtain ⟨_, hqb⟩ := swap_output_val r_in' r_out' eb ob hob
  obtain ⟨hDc, hqc⟩ := swap_output_val r_in r_out ec oc hoc
  rw [hin, hout] at hqb
  set r := r_in.val; set R := r_out.val
  set x := ea.val; set y := eb.val; set E := ec.val
  set Q := oa.val; set P := ob.val
  -- floors are superadditive: x + y ≤ E
  have hxyE : x + y ≤ E := by
    rw [hva, hvb, hvc, hc, Nat.add_mul]; exact Nat.add_div_le_add_div _ _ _
  have hQR : Q ≤ R := by rw [hqa]; exact Nat.div_le_of_le_mul (by nlinarith)
  have hQ : Q * (r + x) ≤ R * x := by rw [hqa]; exact Nat.div_mul_le_self _ _
  have hP : P * (r + a.val + y) ≤ (R - Q) * y := by rw [hqb]; exact Nat.div_mul_le_self _ _
  have hP' : P * (r + x + y) ≤ (R - Q) * y :=
    le_trans (Nat.mul_le_mul_left _ (by omega)) hP
  -- (Q + P)(r + x + y) ≤ R (x + y)
  have h1 : (Q + P) * (r + (x + y)) ≤ R * (x + y) := by
    zify [hQR] at hP' ⊢
    push_cast at hQ ⊢
    have hQz : (Q : ℤ) * (r + x) ≤ R * x := by exact_mod_cast hQ
    nlinarith
  have hpos : 0 < r + (x + y) := by have := Nat.pos_of_ne_zero hDa; omega
  have hQPR : Q + P ≤ R := by nlinarith
  rw [hqc]
  apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hDc)).2
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hxyE
  rw [hd]
  nlinarith

end FffProofs

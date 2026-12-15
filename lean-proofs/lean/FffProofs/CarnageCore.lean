/- Targets 47, 49, 50, 55: the Carnage spend and the buy's revert set.

   `execute_carnage_core` (carnage_execution.rs) and both execute handlers do not translate with
   Aeneas (see docs/batch-carnage.md: "Unreachable" at the buy-swap call and an internal error at
   the handlers' closing brace). So their arithmetic is TRANSCRIBED BY HAND below, line by line,
   from the pinned copy (commit 09fa2c6fc), and every theorem in the "transcription" sections is
   about that transcription, not about Aeneas output. Where the AMM's maths enters (target 49/50)
   it is the LIVE, translated `amm_math` (FffPure, the same math.rs the AMM's swap_sol_pool uses).

   u64 overflow of `swap_amount + sol_from_sale` (a checked add that aborts the instruction) is
   outside the transcription; Nat `-` is Rust's `saturating_sub`. -/
import FffProofs.Spec
import FffProofs.CarnageCap
open Aeneas Aeneas.Std Result fff_pure

namespace FffProofs.Carnage

/-! ## Transcription: carnage_execution.rs:330-347 (the spend) -/

/-- `available_sol = sol_balance.saturating_sub(rent_exempt_min)`;
    `swap_amount = min(available_sol, cap)` (lines 330-334). -/
def swapAmount (bal rent cap : Nat) : Nat := min (bal - rent) cap

/-- `total_buy_amount = min(swap_amount + sol_from_sale, cap)` (lines 339-345). -/
def totalBuy (bal rent cap sale : Nat) : Nat := min (swapAmount bal rent cap + sale) cap

/-- `wrap_amount = total_buy_amount.saturating_sub(sol_from_sale)` (line 347). -/
def wrapAmount (bal rent cap sale : Nat) : Nat := totalBuy bal rent cap sale - sale

/-- **Target 47.** The buy never spends more than the cap. -/
theorem total_buy_le_cap (bal rent cap sale : Nat) : totalBuy bal rent cap sale ≤ cap :=
  min_le_right _ _

/-- **Target 47.** The SOL wrapped out of the vault never exceeds the SOL above rent. -/
theorem wrap_le_available (bal rent cap sale : Nat) :
    wrapAmount bal rent cap sale ≤ bal - rent := by
  unfold wrapAmount totalBuy swapAmount; omega

/-- **Target 47.** The wrap leaves the vault at or above its rent minimum (if it was). -/
theorem wrap_keeps_rent (bal rent cap sale : Nat) (h : rent ≤ bal) :
    rent ≤ bal - wrapAmount bal rent cap sale := by
  have := wrap_le_available bal rent cap sale; omega

/-! ## Target 55: the WSOL account (transcription of lines 191-244 and 336-370) -/

/-- carnage_wsol after the sell, the wrap and the buy: start `w0`, the sale adds `sale`, the wrap
    adds `wrap`, the buy debits exactly `total_buy` (assumption: `swap_exempt` moves exactly
    `amount_in` out of `carnage_wsol`). -/
def wsolAfter (w0 bal rent cap sale : Nat) : Nat :=
  w0 + sale + wrapAmount bal rent cap sale - totalBuy bal rent cap sale

/-- **Target 55.** Sale proceeds are stranded in carnage_wsol exactly when they exceed the cap,
    by exactly `sale - cap`; otherwise the account returns to where it started. -/
theorem wsol_stranded (w0 bal rent cap sale : Nat) :
    wsolAfter w0 bal rent cap sale = w0 + (sale - cap) := by
  unfold wsolAfter wrapAmount totalBuy swapAmount; omega

theorem wsol_nets_zero (w0 bal rent cap sale : Nat) (h : sale ≤ cap) :
    wsolAfter w0 bal rent cap sale = w0 := by rw [wsol_stranded]; omega

theorem wsol_strands (w0 bal rent cap sale : Nat) (h : cap < sale) :
    wsolAfter w0 bal rent cap sale = w0 + (sale - cap) ∧ 0 < sale - cap :=
  ⟨wsol_stranded .., by omega⟩

/-- In the stranded case nothing is wrapped and the buy is exactly the cap. -/
theorem stranded_case_shape (bal rent cap sale : Nat) (h : cap < sale) :
    totalBuy bal rent cap sale = cap ∧ wrapAmount bal rent cap sale = 0 := by
  unfold wrapAmount totalBuy swapAmount; omega

/-- Non-vacuity: a 5 SOL sale against a 3 SOL cap strands 2 SOL. -/
theorem wsol_stranded_witness : wsolAfter 0 10000000000 890880 3000000000 5000000000 = 2000000000 := by
  rw [wsol_stranded]

/-! ## Target 49: the slippage floor (transcription of lines 349-365) vs the LIVE AMM maths -/

/-- `expected = reserve_token * total_buy / (reserve_sol + total_buy)` and
    `min_output = expected * slippage_bps / 10000` (lines 350-362). -/
def minOutput (S T B slip : Nat) : Nat := T * B / (S + B) * slip / 10000

/-- The arithmetic core: with effective input `e ≥ 0.85 B` (and `e ≤ B`), the constant-product
    output `T e / (S + e)` is at least `floor(0.85 floor(T B / (S + B)))`. -/
theorem floor_implied_nat (S T B e : Nat) (heB : e ≤ B) (he : 8500 * B ≤ 10000 * e)
    (hSB : 0 < S + e) : minOutput S T B 8500 ≤ T * e / (S + e) := by
  unfold minOutput
  apply (Nat.le_div_iff_mul_le hSB).mpr
  set X := T * B / (S + B)
  set m := X * 8500 / 10000
  have hm : m * 10000 ≤ X * 8500 := Nat.div_mul_le_self _ _
  have hX : X * (S + B) ≤ T * B := Nat.div_mul_le_self _ _
  have h1 : m * 10000 * (S + e) ≤ X * 8500 * (S + B) :=
    Nat.mul_le_mul hm (by omega)
  have h2 : X * 8500 * (S + B) ≤ T * B * 8500 := by nlinarith
  have h3 : T * B * 8500 ≤ T * e * 10000 := by nlinarith
  nlinarith

/-- **Target 49 (live AMM maths).** For any reserves with `reserve_sol > 0`, any LP fee
    ≤ 500 bps and any buy of at least 10 lamports, the live `calculate_effective_input` and
    `calculate_swap_output` return an output that already meets the atomic path's 85% floor.
    So, with the same-instruction reserve read, the floor can only fire on buys below 10
    lamports (dust). Assumption: `bought` (the vault delta) equals the AMM's `amount_out`
    (Token-2022 transfer without fees). -/
theorem slippage_floor_implied (B S T : U64) (fee : U16) (hfee : fee.val ≤ 500)
    (hB : 10 ≤ B.val) (hS : 0 < S.val) :
    ∃ (e : U128) (q : U64), amm_math.calculate_effective_input B fee = ok (some e) ∧
      amm_math.calculate_swap_output S T e = ok (some q) ∧
      minOutput S.val T.val B.val 8500 ≤ q.val := by
  obtain ⟨e, he, hev⟩ := effective_input_spec B fee (by omega)
  have hB' := U64.val_le_max B
  have heB : e.val ≤ B.val := by
    rw [hev]; apply Nat.div_le_of_le_mul; have : 10000 - fee.val ≤ 10000 := by omega
    nlinarith
  obtain ⟨q, hq, hqv⟩ := swap_output_spec S T e
    (by have : B.val ≤ 18446744073709551615 := by scalar_tac
        omega) (by omega)
  refine ⟨e, q, he, hq, ?_⟩
  rw [hqv]
  apply floor_implied_nat _ _ _ _ heB _ (by omega)
  -- 10000 e > B (10000 - fee) - 10000 ≥ 9500 B - 10000 ≥ 8500 B, as B ≥ 10
  have hlt : B.val * (10000 - fee.val) < (e.val + 1) * 10000 := by
    have := Nat.div_add_mod (B.val * (10000 - fee.val)) 10000
    have := Nat.mod_lt (B.val * (10000 - fee.val)) (show 10000 > 0 by norm_num)
    rw [hev]; nlinarith
  have : 9500 * B.val ≤ B.val * (10000 - fee.val) := by
    have : 9500 ≤ 10000 - fee.val := by omega
    nlinarith
  nlinarith

/-- **Target 49 counter-state (the dust case).** A 2-lamport buy at a 100 bps fee into a pool
    with 1 lamport of SOL and 1000 tokens: the live AMM pays 500 tokens, below the 85% floor
    of 566, so the floor fires. (With 1 lamport the AMM itself rejects the zero effective
    input first: see `buy_revert_iff`.) -/
theorem slippage_floor_fires_on_dust :
    ∃ (e : U128) (q : U64), amm_math.calculate_effective_input 2#u64 100#u16 = ok (some e) ∧
      amm_math.calculate_swap_output 1#u64 1000#u64 e = ok (some q) ∧
      q.val = 500 ∧ minOutput 1 1000 2 8500 = 566 ∧ q.val < minOutput 1 1000 2 8500 := by
  obtain ⟨e, he, hev⟩ := effective_input_spec 2#u64 100#u16 (by decide)
  have he1 : e.val = 1 := by rw [hev]; rfl
  obtain ⟨q, hq, hqv⟩ := swap_output_spec 1#u64 1000#u64 e (by rw [he1]; omega) (by simp [he1])
  have hq5 : q.val = 500 := by rw [hqv, he1]; rfl
  exact ⟨e, q, he, hq, hq5, by decide, by rw [hq5]; decide⟩

/-! ## Target 50: exactly when the Carnage buy reverts -/

/-- The AMM's two non-zero checks (swap_sol_pool.rs:138-151) on the live helpers: the swap step
    passes them iff the effective input is non-zero and the output is non-zero (for `B > 0`).
    Tax `swap_exempt` passes `minimum_amount_out = 0` (swap_exempt.rs:111), so the AMM's own
    slippage check never fires on a Carnage buy. -/
theorem amm_checks_pass_iff (B : U64) (e : U128) (q : U64) (hB : 0 < B.val) :
    (amm_math.check_effective_input_nonzero B e = ok true ↔ e.val ≠ 0) ∧
    (amm_math.check_swap_output_nonzero e q = ok true ↔ (e.val = 0 ∨ q.val ≠ 0)) := by
  constructor
  · unfold amm_math.check_effective_input_nonzero
    by_cases he : e = 0#u128
    · subst he; simp; omega
    · have : e.val ≠ 0 := fun h => he (by scalar_tac)
      simp [he, this]
  · unfold amm_math.check_swap_output_nonzero
    by_cases hq : q = 0#u64
    · subst hq; simp
    · have : q.val ≠ 0 := fun h => hq (by scalar_tac)
      simp [hq, this]

/-- The buy's revert set, in numbers (B > 0, fee ≤ 500, reserves read in the same
    instruction): the AMM rejects it iff the effective input is 0 or the output is 0; the
    Carnage floor (85%) additionally rejects it iff `out < minOutput`, which needs `B < 10`
    (`slippage_floor_implied`). -/
def BuyReverts (S T B fee : Nat) : Prop :=
  let e := B * (10000 - fee) / 10000
  let out := T * e / (S + e)
  e = 0 ∨ out = 0 ∨ out < minOutput S T B 8500

/-- **Target 50.** For buys of at least 10 lamports, the floor term drops out: the buy reverts
    iff the effective input or the output is zero; and the effective input is never zero there,
    so it reverts iff `T * e < S + e` (the pool cannot pay one raw token). -/
theorem buy_revert_iff (S T B fee : Nat) (hfee : fee ≤ 500) (hB : 10 ≤ B) (hS : 0 < S) :
    BuyReverts S T B fee ↔ T * (B * (10000 - fee) / 10000) < S + B * (10000 - fee) / 10000 := by
  unfold BuyReverts
  set e := B * (10000 - fee) / 10000 with he
  have he0 : 9 ≤ e := by
    rw [he]; apply (Nat.le_div_iff_mul_le (by norm_num)).mpr
    have : 9500 ≤ 10000 - fee := by omega
    nlinarith
  have heB : e ≤ B := by
    rw [he]; apply Nat.div_le_of_le_mul; have : 10000 - fee ≤ 10000 := by omega
    nlinarith
  have hfl : minOutput S T B 8500 ≤ T * e / (S + e) := by
    apply floor_implied_nat _ _ _ _ heB _ (by omega)
    have hlt : B * (10000 - fee) < (e + 1) * 10000 := by
      have := Nat.div_add_mod (B * (10000 - fee)) 10000
      have := Nat.mod_lt (B * (10000 - fee)) (show 10000 > 0 by norm_num)
      rw [he]; nlinarith
    have : 9500 * B ≤ B * (10000 - fee) := by
      have : 9500 ≤ 10000 - fee := by omega
      nlinarith
    nlinarith
  have hpos : 0 < S + e := by omega
  constructor
  · rintro (h | h | h)
    · omega
    · exact (Nat.div_eq_zero_iff_lt hpos).mp h
    · omega
  · intro h; right; left; exact (Nat.div_eq_zero_iff_lt hpos).mpr h

/-- **Target 50, the dust buys.** A 1-lamport buy always reverts (effective input 0 at any fee
    ≥ 1 bps). This is the "vault holds only a few spendable lamports" case: the buy amount is
    `min(available, cap)`, the revert rolls the whole instruction back (Solana semantics), the
    trigger stays pending, and `expire_ok` clears it once the clock passes the deadline. -/
theorem one_lamport_reverts (S T fee : Nat) (hfee : 1 ≤ fee) (hfee' : fee ≤ 10000) :
    BuyReverts S T 1 fee := by
  unfold BuyReverts; left
  apply (Nat.div_eq_zero_iff_lt (by norm_num)).mpr; omega

/-! ### Target 50 tied to the LIVE AMM helpers -/

theorem eff_check_false_iff (B : U64) (e : U128) (hB : 0 < B.val) :
    amm_math.check_effective_input_nonzero B e = ok false ↔ e.val = 0 := by
  unfold amm_math.check_effective_input_nonzero
  by_cases he : e = 0#u128
  · subst he; simp; omega
  · have : e.val ≠ 0 := fun h => he (by scalar_tac)
    simp [he, this]

theorem out_check_false_iff (e : U128) (q : U64) :
    amm_math.check_swap_output_nonzero e q = ok false ↔ (q.val = 0 ∧ e.val ≠ 0) := by
  unfold amm_math.check_swap_output_nonzero
  by_cases hq : q = 0#u64
  · subst hq; simp
    constructor
    · intro h; scalar_tac
    · intro h; scalar_tac
  · have : q.val ≠ 0 := fun h => hq (by scalar_tac)
    simp [hq, this]

/-- **Target 50 on the live AMM helpers.** For any buy `B > 0`, reserves and fee ≤ 10000, the
    live `calculate_effective_input` returns `e`, and `BuyReverts` holds exactly when the live
    zero-input check fails on `e`, or the live `calculate_swap_output` returns `q` and either the
    live zero-output check fails or `q` is below the transcribed 85% floor. (The AMM's own
    slippage check gets `minimum_amount_out = 0` from `swap_exempt`, so it never fires.) -/
theorem buy_reverts_live (B S T : U64) (fee : U16) (hfee : fee.val ≤ 10000) (hB : 0 < B.val) :
    ∃ e : U128, amm_math.calculate_effective_input B fee = ok (some e) ∧
      (BuyReverts S.val T.val B.val fee.val ↔
        (amm_math.check_effective_input_nonzero B e = ok false ∨
         ∃ q : U64, amm_math.calculate_swap_output S T e = ok (some q) ∧
           (amm_math.check_swap_output_nonzero e q = ok false ∨
            q.val < minOutput S.val T.val B.val 8500))) := by
  obtain ⟨e, he, hev⟩ := effective_input_spec B fee hfee
  refine ⟨e, he, ?_⟩
  rw [eff_check_false_iff B e hB]
  unfold BuyReverts
  simp only [← hev]
  by_cases h0 : e.val = 0
  · simp [h0]
  · have heB : e.val ≤ B.val := by
      rw [hev]; apply Nat.div_le_of_le_mul; have : 10000 - fee.val ≤ 10000 := by omega
      nlinarith
    obtain ⟨q, hq, hqv⟩ := swap_output_spec S T e
      (by have : B.val ≤ 18446744073709551615 := by scalar_tac
          omega) (by omega)
    simp only [out_check_false_iff]
    constructor
    · rintro (h | h | h)
      · exact absurd h h0
      · exact Or.inr ⟨q, hq, Or.inl ⟨by rw [hqv]; exact h, h0⟩⟩
      · exact Or.inr ⟨q, hq, Or.inr (by rw [hqv]; exact h)⟩
    · rintro (h | ⟨q', hq', h⟩)
      · exact absurd h h0
      · rw [hq] at hq'
        have hqq : q = q' := by simpa using hq'
        subst hqq
        rcases h with ⟨h, -⟩ | h
        · right; left; rw [← hqv]; exact h
        · right; right; rw [← hqv]; exact h

/-- **Target 50, live.** A 1-lamport buy at any fee of 1-10000 bps: the live effective input
    is 0 and the live zero-input check fails, so the AMM rejects it. -/
theorem one_lamport_reverts_live (fee : U16) (hfee : 1 ≤ fee.val) (hfee' : fee.val ≤ 10000) :
    ∃ e : U128, amm_math.calculate_effective_input 1#u64 fee = ok (some e) ∧ e.val = 0 ∧
      amm_math.check_effective_input_nonzero 1#u64 e = ok false := by
  obtain ⟨e, he, hev⟩ := effective_input_spec 1#u64 fee hfee'
  have h0 : e.val = 0 := by
    rw [hev]; apply (Nat.div_eq_zero_iff_lt (by norm_num)).mpr; simp; omega
  exact ⟨e, he, h0, (eff_check_false_iff _ e (by simp)).mpr h0⟩

end FffProofs.Carnage

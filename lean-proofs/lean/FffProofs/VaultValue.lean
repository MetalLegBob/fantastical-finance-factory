import FffProofs.VaultTokens
open Aeneas Aeneas.Std Result fff_vault
namespace FffProofs.Vault
set_option linter.unusedSimpArgs false

theorem spec_of_ok (i o : Pubkey) (a out : U64)
    (h : instructions.convert.compute_output i o a = ok (.Ok out)) :
    convSpec i o a.val = some out.val := by
  rcases compute_output_cases i o a with ⟨out', h', hs⟩ | ⟨h', -⟩
  · rw [h] at h'; simp at h'; rw [h']; exact hs
  · rw [h] at h'; simp at h'

/-- Target 20's measure: ZIG and ZAG count 1, MOTION counts 100, anything else 0. -/
def wt (m : Pubkey) : Nat := if m = PROFIT then 100 else if m = CRIME ∨ m = FRAUD then 1 else 0

/-- What the vault keeps from one conversion, in `wt` units: `amount mod 100` from ZIG/ZAG →
    MOTION, nothing from MOTION → ZIG/ZAG. -/
theorem spec_weight (i o : Pubkey) (a n : Nat) (h : convSpec i o a = some n) :
    wt i * a = wt o * n + (if i = PROFIT then 0 else a % 100) := by
  have h1 := crime_ne_fraud; have h2 := crime_ne_profit; have h3 := fraud_ne_profit
  unfold convSpec at h
  split_ifs at h with ha hio hcf hd hp hm <;> simp at h <;> subst h
  · rcases hcf.1 with rfl | rfl <;> simp [wt, hcf.2, h1, h2, h3, Ne.symm h2, Ne.symm h3] <;> omega
  · rcases hp.2 with rfl | rfl <;> simp [wt, hp.1, h1, h2, h3, Ne.symm h2, Ne.symm h3] <;> ring

/-- Target 20, generic step: a conversion that the spec allows (`convSpec`), carried out as the two
    Token-2022 legs, never lowers the vault's `wt` holdings; when the output goes to an account
    the vault does not own, they rise by exactly `amount mod 100` (ZIG/ZAG → MOTION) or 0. -/
theorem conv_value (L L1 L2 : Ledger) (ui i vi u vo o uo vc VC : Pubkey) (eff out : Nat)
    (S : Finset Pubkey) (hspec : convSpec i o eff = some out)
    (hT1 : TransferOk L L1 ui i vi u eff) (hT2 : TransferOk L1 L2 vo o uo vc out)
    (hU : u ≠ VC) (hD : NoDelegate L VC) (hS : Covers L VC S)
    (hvi : (L vi).owner = VC) (hvo : (L vo).owner = VC) :
    Hold L VC wt S ≤ Hold L2 VC wt S ∧
    ((L uo).owner ≠ VC →
      Hold L2 VC wt S = Hold L VC wt S + (if i = PROFIT then 0 else eff % 100)) := by
  obtain ⟨h, -, -⟩ := two_legs L L1 L2 ui i vi u vo o uo vc VC eff out wt S hT1 hT2 hU hD hS hvi hvo
  have hw := spec_weight i o eff out hspec
  refine ⟨?_, fun hn => ?_⟩
  · split_ifs at h <;> omega
  · rw [if_neg hn] at h; split_ifs at hw ⊢ <;> omega

/-- Target 20 on the live `convert`: the handler's two CPIs are the user's `amount_in` into the
    vault and the computed output out of it (signed by the vault PDA), and for any ledger moves
    Token-2022 allows for those two calls (T22V), the vault's `ZIG + ZAG + 100 × MOTION` never
    falls; it rises by exactly `amount_in mod 100` (ZIG/ZAG → MOTION) or 0 (MOTION → ZIG/ZAG)
    when the output goes to an account the vault does not own. -/
theorem convert_never_loses (ctx ctx' : ConvCtx) (a : U64)
    (h : instructions.convert.handler ctx a = ok (.Ok (), ctx'))
    (VC : Pubkey) (S : Finset Pubkey) (L L1 L2 : Ledger)
    (hU : ctx.accounts.user.info.key ≠ VC) (hD : NoDelegate L VC) (hS : Covers L VC S)
    (hvi : (L ctx.accounts.vault_input.info.key).owner = VC)
    (hvo : (L ctx.accounts.vault_output.info.key).owner = VC) :
    ∃ out hin hout, T1 ctx a hin = ok (.Ok ()) ∧ T2 ctx out hout = ok (.Ok ()) ∧
      (TransferOk L L1 ctx.accounts.user_input_account.info.key ctx.accounts.input_mint.info.key
          ctx.accounts.vault_input.info.key ctx.accounts.user.info.key a.val →
       TransferOk L1 L2 ctx.accounts.vault_output.info.key ctx.accounts.output_mint.info.key
          ctx.accounts.user_output_account.info.key ctx.accounts.vault_config.info.key out.val →
       Hold L VC wt S ≤ Hold L2 VC wt S ∧
       ((L ctx.accounts.user_output_account.info.key).owner ≠ VC →
         Hold L2 VC wt S = Hold L VC wt S +
           (if ctx.accounts.input_mint.info.key = PROFIT then 0 else a.val % 100))) := by
  obtain ⟨out, hin, hout, hco, h1, h2, -⟩ := convert_ok_inv ctx ctx' a h
  exact ⟨out, hin, hout, h1, h2, fun hT1 hT2 =>
    conv_value L L1 L2 _ _ _ _ _ _ _ _ VC a.val out.val S (spec_of_ok _ _ _ _ hco) hT1 hT2 hU hD hS
      hvi hvo⟩

/-- Target 20 on the live `convert_v2` (all three modes): as `convert_never_loses`, for the
    effective amount `eff` the handler computed. -/
theorem convert_v2_never_loses (ctx ctx' : ConvCtx) (a minOut pre : U64)
    (h : instructions.convert_v2.handler ctx a minOut pre = ok (.Ok (), ctx'))
    (VC : Pubkey) (S : Finset Pubkey) (L L1 L2 : Ledger)
    (hU : ctx.accounts.user.info.key ≠ VC) (hD : NoDelegate L VC) (hS : Covers L VC S)
    (hvi : (L ctx.accounts.vault_input.info.key).owner = VC)
    (hvo : (L ctx.accounts.vault_output.info.key).owner = VC) :
    ∃ eff out hin hout, T1 ctx eff hin = ok (.Ok ()) ∧ T2 ctx out hout = ok (.Ok ()) ∧
      (TransferOk L L1 ctx.accounts.user_input_account.info.key ctx.accounts.input_mint.info.key
          ctx.accounts.vault_input.info.key ctx.accounts.user.info.key eff.val →
       TransferOk L1 L2 ctx.accounts.vault_output.info.key ctx.accounts.output_mint.info.key
          ctx.accounts.user_output_account.info.key ctx.accounts.vault_config.info.key out.val →
       Hold L VC wt S ≤ Hold L2 VC wt S ∧
       ((L ctx.accounts.user_output_account.info.key).owner ≠ VC →
         Hold L2 VC wt S = Hold L VC wt S +
           (if ctx.accounts.input_mint.info.key = PROFIT then 0 else eff.val % 100))) := by
  obtain ⟨-, eff, out, hin, hout, -, -, -, -, hco, h1, h2, -⟩ := convert_v2_ok_inv ctx ctx' a minOut pre h
  exact ⟨eff, out, hin, hout, h1, h2, fun hT1 hT2 =>
    conv_value L L1 L2 _ _ _ _ _ _ _ _ VC eff.val out.val S (spec_of_ok _ _ _ _ hco) hT1 hT2 hU hD
      hS hvi hvo⟩

/-- Target 86 on the live `convert_v2`: the only debit from the user is the first CPI, from
    `user_input_account`, which the code checks is owned by the signer; in delta and convert-all
    modes (`amount_in = 0`) the amount is at most the account's balance as loaded; in exact mode
    it is `amount_in`, and Token-2022 (T22V) refuses more than the balance. So in every mode the
    spend is at most the signer's own balance. `hbal`: Anchor loads the account as it is in the
    ledger at the start of the instruction. -/
theorem convert_v2_spends_own (ctx ctx' : ConvCtx) (a minOut pre : U64)
    (h : instructions.convert_v2.handler ctx a minOut pre = ok (.Ok (), ctx'))
    (L L1 : Ledger)
    (hbal : (L ctx.accounts.user_input_account.info.key).amount =
      ctx.accounts.user_input_account.amount.val) :
    ctx.accounts.user_input_account.owner = ctx.accounts.user.info.key ∧
    ∃ eff hin, T1 ctx eff hin = ok (.Ok ()) ∧ (0 < a.val → eff = a) ∧
      (a.val = 0 → eff.val ≤ (L ctx.accounts.user_input_account.info.key).amount) ∧
      (TransferOk L L1 ctx.accounts.user_input_account.info.key ctx.accounts.input_mint.info.key
          ctx.accounts.vault_input.info.key ctx.accounts.user.info.key eff.val →
        eff.val ≤ (L ctx.accounts.user_input_account.info.key).amount) := by
  obtain ⟨hown, eff, out, hin, hout, hex, hdl, hall, -, -, h1, -, -⟩ :=
    convert_v2_ok_inv ctx ctx' a minOut pre h
  refine ⟨hown, eff, hin, h1, hex, fun ha => ?_, fun hT => hT.2.2.1⟩
  rw [hbal]
  by_cases hp : 0 < pre.val
  · have := hdl ha hp; omega
  · rw [hall ha (by omega)]

/-! ## Target 85: exactly when a conversion is rejected -/

/-- `compute_output` never panics: it always returns a value. -/
theorem compute_output_total (i o : Pubkey) (a : U64) :
    ∃ r, instructions.convert.compute_output i o a = ok r := by
  rcases compute_output_cases i o a with ⟨out, h, -⟩ | ⟨h, -⟩ <;> exact ⟨_, h⟩

/-- Target 85: a conversion is rejected (returns an error, no panic) exactly when the amount is
    zero, the mints are the same, the pair is not ZIG/ZAG ↔ MOTION, ZIG/ZAG → MOTION gives zero
    (under 100 raw units), or MOTION → ZIG/ZAG overflows `u64` at `× 100`. -/
theorem compute_output_rejects_iff (i o : Pubkey) (a : U64) :
    instructions.convert.compute_output i o a = ok (.Err ()) ↔
      (a.val = 0 ∨ i = o ∨
       ¬(((i = CRIME ∨ i = FRAUD) ∧ o = PROFIT) ∨ (i = PROFIT ∧ (o = CRIME ∨ o = FRAUD))) ∨
       ((i = CRIME ∨ i = FRAUD) ∧ o = PROFIT ∧ a.val < 100) ∨
       (i = PROFIT ∧ (o = CRIME ∨ o = FRAUD) ∧ U64.max < a.val * 100)) := by
  have hnone : instructions.convert.compute_output i o a = ok (.Err ()) ↔ convSpec i o a.val = none := by
    rcases compute_output_cases i o a with ⟨out, h, hs⟩ | ⟨h, hs⟩
    · rw [h, hs]; simp
    · rw [h, hs]; simp
  rw [hnone]
  have h1 := crime_ne_fraud; have h2 := crime_ne_profit; have h3 := fraud_ne_profit
  by_cases hio : i = o
  · subst hio; simp [convSpec]
  rcases key_cases i with rfl | rfl | rfl | ⟨i1, i2, i3⟩ <;>
  rcases key_cases o with rfl | rfl | rfl | ⟨o1, o2, o3⟩ <;>
  simp_all [convSpec, Ne.symm h1, Ne.symm h2, Ne.symm h3] <;> omega

/-! ## Target 84: round trips -/

/-- Target 84 (first half): MOTION → ZIG (or ZAG) → MOTION gives back exactly the start. -/
theorem motion_round_trip (X : Pubkey) (hX : X = CRIME ∨ X = FRAUD) (a z : U64)
    (h1 : instructions.convert.compute_output PROFIT X a = ok (.Ok z)) :
    ∃ a', instructions.convert.compute_output X PROFIT z = ok (.Ok a') ∧ a'.val = a.val := by
  have h2 := crime_ne_profit; have h3 := fraud_ne_profit
  have s1 := spec_of_ok _ _ _ _ h1
  have hXP : X ≠ PROFIT := by rcases hX with rfl | rfl <;> assumption
  have hz : z.val = a.val * 100 ∧ 0 < a.val := by
    unfold convSpec at s1; split_ifs at s1 <;> simp_all <;> omega
  rcases compute_output_cases X PROFIT z with ⟨a', h, hs⟩ | ⟨h, hs⟩
  · refine ⟨a', h, ?_⟩
    unfold convSpec at hs; split_ifs at hs <;> simp_all <;> omega
  · exfalso; unfold convSpec at hs; split_ifs at hs <;> simp_all <;> omega

/-- Target 84 (second half): ZIG (or ZAG) → MOTION → ZIG (or ZAG) loses exactly `a mod 100`. -/
theorem zig_round_trip (X Y : Pubkey) (hX : X = CRIME ∨ X = FRAUD) (hY : Y = CRIME ∨ Y = FRAUD)
    (a m : U64) (h1 : instructions.convert.compute_output X PROFIT a = ok (.Ok m)) :
    ∃ z, instructions.convert.compute_output PROFIT Y m = ok (.Ok z) ∧
      z.val = a.val - a.val % 100 := by
  have h2 := crime_ne_profit; have h3 := fraud_ne_profit
  have s1 := spec_of_ok _ _ _ _ h1
  have hXP : X ≠ PROFIT := by rcases hX with rfl | rfl <;> assumption
  have hYP : Y ≠ PROFIT := by rcases hY with rfl | rfl <;> assumption
  have hm : m.val = a.val / 100 ∧ 0 < m.val := by
    unfold convSpec at s1; split_ifs at s1 <;> simp_all <;> omega
  have hmax : a.val ≤ U64.max := by scalar_tac
  rcases compute_output_cases PROFIT Y m with ⟨z, h, hs⟩ | ⟨h, hs⟩
  · refine ⟨z, h, ?_⟩
    unfold convSpec at hs; split_ifs at hs <;> simp_all <;> omega
  · exfalso; unfold convSpec at hs; split_ifs at hs <;> simp_all <;> omega

end FffProofs.Vault

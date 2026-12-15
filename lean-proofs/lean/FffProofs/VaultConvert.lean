import FffProofs.VaultKeys
open Aeneas Aeneas.Std Result fff_vault
namespace FffProofs.Vault
set_option linter.unusedSimpArgs false

abbrev Pubkey := anchor_lang.Pubkey

/-- What a conversion should give, written independently of the code. -/
def convSpec (i o : Pubkey) (a : Nat) : Option Nat :=
  if a = 0 then none
  else if i = o then none
  else if (i = CRIME ∨ i = FRAUD) ∧ o = PROFIT then (if a / 100 = 0 then none else some (a / 100))
  else if i = PROFIT ∧ (o = CRIME ∨ o = FRAUD) then
    (if a * 100 ≤ U64.max then some (a * 100) else none)
  else none

theorem div100 (a : U64) : ∃ q : U64, a / constants.CONVERSION_RATE = ok q ∧ q.val = a.val / 100 := by
  have := UScalar.div_spec a (y := constants.CONVERSION_RATE) (by simp [constants.CONVERSION_RATE])
  simpa [constants.CONVERSION_RATE] using this

theorem mul100 (a : U64) :
    (∃ z : U64, U64.checked_mul a constants.CONVERSION_RATE = some z ∧ z.val = a.val * 100 ∧
        a.val * 100 ≤ U64.max) ∨
      (U64.checked_mul a constants.CONVERSION_RATE = none ∧ ¬ a.val * 100 ≤ U64.max) := by
  have := U64.checked_mul_bv_spec a constants.CONVERSION_RATE
  split at this
  · rename_i z hz; left; refine ⟨z, hz, ?_, ?_⟩ <;> simp_all [constants.CONVERSION_RATE]
  · rename_i hz; right; refine ⟨hz, ?_⟩; simpa [constants.CONVERSION_RATE] using this

theorem key_cases (k : Pubkey) : k = CRIME ∨ k = FRAUD ∨ k = PROFIT ∨ (k ≠ CRIME ∧ k ≠ FRAUD ∧ k ≠ PROFIT) := by
  by_cases h1 : k = CRIME <;> by_cases h2 : k = FRAUD <;> by_cases h3 : k = PROFIT <;> simp_all

theorem compute_output_cases (i o : Pubkey) (a : U64) :
    (∃ out : U64, instructions.convert.compute_output i o a = ok (.Ok out) ∧
        convSpec i o a.val = some out.val) ∨
      (instructions.convert.compute_output i o a = ok (.Err ()) ∧ convSpec i o a.val = none) := by
  rw [compute_output_eq]
  unfold instructions.convert.compute_output_with_mints
  obtain ⟨q, hq, hqv⟩ := div100 a
  have hne := crime_ne_fraud; have hne2 := crime_ne_profit; have hne3 := fraud_ne_profit
  rcases key_cases i with rfl | rfl | rfl | ⟨h1, h2, h3⟩ <;>
  rcases key_cases o with rfl | rfl | rfl | ⟨h1', h2', h3'⟩ <;>
  by_cases ha : 0 < a.val <;>
  rcases mul100 a with ⟨z, hz, hzv, hzle⟩ | ⟨hz, hzle⟩
  all_goals (simp [anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
    core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default, convSpec, lift,
    core.option.Option.ok_or_else,
    instructions.convert.compute_output_with_mints.closure.Insts.CoreOpsFunctionFnOnceTupleError.call_once,
    anchor_lang.error.Error.Insts.CoreConvertFromVaultError.from, hne, hne2, hne3, Ne.symm hne,
    Ne.symm hne2, Ne.symm hne3, *])
  all_goals (by_cases h100 : 100 ≤ a.val <;> (try simp [h100, hqv, *]) <;> omega)

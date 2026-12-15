/- Targets 22 and 23: the tax amount. Rust: tax/helpers/tax_math.rs `calculate_tax` (09fa2c6fc). -/
import FffProofs.Spec
open Aeneas Aeneas.Std Result fff_pure

namespace FffProofs

/-- Target 22: for every u64 amount and every bps ≤ 10000, the tax is computed (never `None`,
    no overflow) as floor(amount × bps / 10000), and it is never more than the amount. -/
theorem tax_le_amount (a : U64) (bps : U16) (hb : bps.val ≤ 10000) :
    ∃ t : U64, tax_math.calculate_tax a bps = ok (some t) ∧
      t.val = a.val * bps.val / 10000 ∧ t.val ≤ a.val := by
  obtain ⟨t, h, hv⟩ := calculate_tax_spec a bps hb
  refine ⟨t, h, hv, ?_⟩
  rw [hv]; apply Nat.div_le_of_le_mul; nlinarith

/-- Target 23: with bps < 10000, whenever the amount is ≥ 1 the amount left after tax is ≥ 1.
    (The handlers' `InsufficientInput` / `InsufficientOutput` checks on amount − tax therefore
    cannot fire at the live rates, which are all ≤ 1400 bps.) -/
theorem after_tax_pos (a : U64) (bps : U16) (hb : bps.val < 10000) (ha : 1 ≤ a.val)
    (t : U64) (h : tax_math.calculate_tax a bps = ok (some t)) :
    1 ≤ a.val - t.val := by
  obtain ⟨t', h', hv⟩ := calculate_tax_spec a bps (by omega)
  rw [h'] at h
  have := Result.ok_injective h
  simp only [Option.some.injEq] at this
  subst this
  have : a.val * bps.val / 10000 < a.val := by
    apply Nat.div_lt_of_lt_mul; nlinarith
  omega

end FffProofs

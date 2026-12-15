/- The `amm_unfold` simp set: every transparent fill and library helper the AMM handler proofs
   unfold. Declared in its own module because a simp attribute must be registered before use. -/
import Lean
register_simp_attr amm_unfold

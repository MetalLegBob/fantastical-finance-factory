/- DEC-554 follow-up to target 18: the round trip INCLUDING the Tax layer.

   Live flow at 09fa2c6fc (read from the handlers; the handlers themselves are not extracted):
   - Buy (`tax-program/src/instructions/swap_sol_buy.rs:136-146, 216`):
       tax₁ = calculate_tax(amount_in, buy_bps); sol_to_swap = amount_in − tax₁ (checked_sub);
       the AMM is called with sol_to_swap.
   - Sell (`swap_sol_sell.rs:297-319`):
       gross = AMM output (balance diff of the WSOL intermediary);
       tax₂ = calculate_tax(gross, sell_bps); net = gross − tax₂ (checked_sub); user gets net.
   Assumed: the tokens the buyer receives equal the AMM output. This is enforced in code: the AMM
   and Tax reject any mint with a non-zero transfer fee before moving value
   (`amm/helpers/mint_policy.rs:26-71`, canon 06), so balance diffs equal the amounts sent. Also
   assumed: the two legs run back to back on the same pool. The tax rates may differ between the legs (any bps ≤ 10000). -/
import FffProofs.AmmMore
import FffProofs.Tax
open Aeneas Aeneas.Std Result fff_pure

namespace FffProofs

/-- Round trip with tax: pay `amount_in` SOL, buy, sell everything straight back. What you get
    back plus both taxes is at most what you paid. In particular you never get back more than you
    paid, and the shortfall is at least the two taxes. -/
theorem round_trip_with_tax_no_profit
    (amount_in : U64) (buy_bps sell_bps : U16)
    (hb1 : buy_bps.val ≤ 10000) (hb2 : sell_bps.val ≤ 10000)
    (tax1 : U64) (ht1 : tax_math.calculate_tax amount_in buy_bps = ok (some tax1))
    (sol_to_swap : U64) (hs : sol_to_swap.val = amount_in.val - tax1.val)
    (r_in r_out : U64) (fee : U16) (e1 : U128) (o1 : U64)
    (he1 : amm_math.calculate_effective_input sol_to_swap fee = ok (some e1))
    (ho1 : amm_math.calculate_swap_output r_in r_out e1 = ok (some o1))
    (r_in' r_out' : U64) (hin : r_in'.val = r_in.val + sol_to_swap.val)
    (hout : r_out'.val = r_out.val - o1.val)
    (e2 : U128) (gross : U64)
    (he2 : amm_math.calculate_effective_input o1 fee = ok (some e2))
    (ho2 : amm_math.calculate_swap_output r_out' r_in' e2 = ok (some gross))
    (tax2 : U64) (ht2 : tax_math.calculate_tax gross sell_bps = ok (some tax2))
    (net : U64) (hnet : net.val = gross.val - tax2.val) :
    net.val + tax1.val + tax2.val ≤ amount_in.val ∧
    tax1.val = amount_in.val * buy_bps.val / 10000 ∧
    tax2.val = gross.val * sell_bps.val / 10000 := by
  obtain ⟨t1, h1, h1v, h1le⟩ := tax_le_amount amount_in buy_bps hb1
  obtain ⟨t2, h2, h2v, h2le⟩ := tax_le_amount gross sell_bps hb2
  rw [ht1] at h1; rw [ht2] at h2
  have e1' : tax1 = t1 := Option.some.inj (Result.ok_injective h1)
  have e2' : tax2 = t2 := Option.some.inj (Result.ok_injective h2)
  subst e1' e2'
  have hrt := round_trip_no_profit sol_to_swap r_in r_out fee e1 o1 he1 ho1 r_in' r_out' hin hout
    e2 gross he2 ho2
  exact ⟨by omega, h1v, h2v⟩

end FffProofs

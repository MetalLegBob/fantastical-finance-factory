/- Target 100 (batch layout), part 5: the mirrored constants agree.

   All values are the machine-translated Rust constants (pinned files, 09fa2c6fc):
   - Epoch's `AMM_FEE_BPS` (epoch-program/src/constants.rs:278; in lean/FffCarnage, a copy of the
     same pinned file, sha256 b225b2b4…, also copied as rust/fff_epoch_sm and rust/fff_epoch) and
     the AMM's `SOL_POOL_FEE_BPS` (amm/src/constants.rs:19; lean/FffLayoutAmm).
   - Tax's named split constants (tax-program/src/constants.rs; lean/FffLayoutTax) and the inline
     constants `split_distribution` actually uses (helpers/tax_math.rs; lean/FffPure).
   The AMM does not read `SOL_POOL_FEE_BPS`: a pool's fee is an `initialize_pool` argument capped
   at `MAX_LP_FEE_BPS` (500). That every live pool's `lp_fee_bps` is 100 is a chain fact, read
   (read-only RPC) and recorded in docs/batch-layout.md, not a theorem. -/
import FffCarnage.Funs
import FffLayoutAmm.Funs
import FffLayoutTax.Funs
import FffPure.Funs
import FffProofs.TaxSplit
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace FffProofs.Layout

/-- **Epoch's AMM fee (used by Carnage's slippage bound) equals the AMM's SOL-pool fee: 100 bps.** -/
theorem amm_fee_mirror :
    fff_carnage.constants.AMM_FEE_BPS = fff_layout_amm.constants.SOL_POOL_FEE_BPS := by
  unfold fff_carnage.constants.AMM_FEE_BPS fff_layout_amm.constants.SOL_POOL_FEE_BPS; rfl

theorem amm_fee_is_100 : fff_carnage.constants.AMM_FEE_BPS.val = 100 := by
  unfold fff_carnage.constants.AMM_FEE_BPS; rfl

/-- The pool fee 100 bps is within the AMM's initialisation cap (500). -/
theorem sol_pool_fee_within_cap :
    fff_layout_amm.constants.SOL_POOL_FEE_BPS.val ≤ fff_layout_amm.constants.MAX_LP_FEE_BPS.val := by
  unfold fff_layout_amm.constants.MAX_LP_FEE_BPS fff_layout_amm.constants.SOL_POOL_FEE_BPS; decide

/-- **Tax's named split constants are the inline ones `split_distribution` uses.** -/
theorem staking_bps_mirror :
    fff_layout_tax.constants.STAKING_BPS = fff_pure.tax_math.split_distribution.STAKING_BPS := by
  unfold fff_layout_tax.constants.STAKING_BPS fff_pure.tax_math.split_distribution.STAKING_BPS; rfl

theorem carnage_bps_mirror :
    fff_layout_tax.constants.CARNAGE_BPS = fff_pure.tax_math.split_distribution.CARNAGE_BPS := by
  unfold fff_layout_tax.constants.CARNAGE_BPS fff_pure.tax_math.split_distribution.CARNAGE_BPS; rfl

theorem bps_denominator_mirror :
    fff_layout_tax.constants.BPS_DENOMINATOR = fff_pure.tax_math.split_distribution.BPS_DENOM := by
  unfold fff_layout_tax.constants.BPS_DENOMINATOR fff_pure.tax_math.split_distribution.BPS_DENOM; rfl

/-- The UNUSED `TREASURY_BPS` (500, "not used in calculation") is exactly the remainder the inline
    split leaves to the treasury: 10_000 − 7_100 − 2_400. -/
theorem treasury_bps_is_remainder :
    fff_layout_tax.constants.TREASURY_BPS.val =
      fff_pure.tax_math.split_distribution.BPS_DENOM.val
        - fff_pure.tax_math.split_distribution.STAKING_BPS.val
        - fff_pure.tax_math.split_distribution.CARNAGE_BPS.val := by
  unfold fff_layout_tax.constants.TREASURY_BPS fff_pure.tax_math.split_distribution.BPS_DENOM
    fff_pure.tax_math.split_distribution.STAKING_BPS fff_pure.tax_math.split_distribution.CARNAGE_BPS
  rfl

/-- The three shares are 71 / 24 / 5 and sum to the denominator. -/
theorem split_shares_sum :
    fff_layout_tax.constants.STAKING_BPS.val + fff_layout_tax.constants.CARNAGE_BPS.val
      + fff_layout_tax.constants.TREASURY_BPS.val = fff_layout_tax.constants.BPS_DENOMINATOR.val := by
  unfold fff_layout_tax.constants.STAKING_BPS fff_layout_tax.constants.CARNAGE_BPS
    fff_layout_tax.constants.TREASURY_BPS fff_layout_tax.constants.BPS_DENOMINATOR
  rfl

/-- **The unused `MICRO_TAX_THRESHOLD` (4) is the inline micro-tax cut-off**: below it the live
    `split_distribution` sends everything to staking; at it, it does not short-circuit. -/
theorem micro_threshold_mirror (total : U64)
    (h : total.val < fff_layout_tax.constants.MICRO_TAX_THRESHOLD.val) :
    fff_pure.tax_math.split_distribution total = ok (some (total, 0#u64, 0#u64)) := by
  unfold fff_layout_tax.constants.MICRO_TAX_THRESHOLD at h
  unfold fff_pure.tax_math.split_distribution
  have : total < 4#u64 := by scalar_tac
  simp [this]

theorem micro_threshold_value : fff_layout_tax.constants.MICRO_TAX_THRESHOLD.val = 4 := by
  unfold fff_layout_tax.constants.MICRO_TAX_THRESHOLD; rfl

end FffProofs.Layout

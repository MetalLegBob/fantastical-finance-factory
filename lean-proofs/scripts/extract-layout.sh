#!/bin/sh
# Target 100 (batch layout): extra Aeneas models from the existing pinned crates, kept separate so
# the main models (FffTax, FffAmm) are untouched.
#  - FffLayoutTax: the Tax program's raw PoolState readers (faction_pool_reader, pool_reader), its
#    ArbConfig mirror struct, and the split constants in constants.rs.
#  - FffLayoutAmm: the AMM's SOL_POOL_FEE_BPS / MAX_LP_FEE_BPS constants.
# Gap fills: lean/FffLayoutTax/FunsExternal.lean (docs/batch-layout.md, gaps L1-L8).
set -eu
cd "$(dirname "$0")/.."
. "$HOME/.cargo/env"
T="$PWD/toolchain/aeneas/bin"
( cd rust/fff_tax && "$T/charon" cargo --preset=aeneas \
    --start-from crate::helpers::faction_pool_reader::read_faction_pool \
    --start-from crate::helpers::pool_reader::read_pool_reserves \
    --start-from crate::helpers::pool_reader::read_pool_mint_a \
    --start-from crate::state::arb_config_reader::ArbConfig \
    --start-from crate::constants::STAKING_BPS --start-from crate::constants::CARNAGE_BPS \
    --start-from crate::constants::TREASURY_BPS --start-from crate::constants::BPS_DENOMINATOR \
    --start-from crate::constants::MICRO_TAX_THRESHOLD \
    --dest-file ../../fff_layout_tax.llbc )
"$T/aeneas" -backend lean -namespace fff_layout_tax -split-files -dest lean/FffLayoutTax fff_layout_tax.llbc
( cd rust/fff_amm && "$T/charon" cargo --preset=aeneas \
    --start-from crate::constants::SOL_POOL_FEE_BPS --start-from crate::constants::MAX_LP_FEE_BPS \
    --dest-file ../../fff_layout_amm.llbc )
"$T/aeneas" -backend lean -namespace fff_layout_amm -split-files -dest lean/FffLayoutAmm fff_layout_amm.llbc
# Repo-relative source paths in the generated comments (as extract.sh does).
for f in lean/FffLayoutTax/*.lean lean/FffLayoutAmm/*.lean; do
  sed -i '' "s|$PWD/||g" "$f"
done
# The `@[discriminant isize]` attribute on `TaxError` generates an ANONYMOUS instance whose
# auto-name (`instDiscriminantTaxErrorIsize`) ignores the namespace, so it collides with the same
# instance in lean/FffTax when both models are imported. The instance is unused by this model
# (no `as` cast of a TaxError), so the attribute is dropped here (docs/batch-layout.md).
perl -0pi -e 's/\@\[discriminant isize\]\ninductive errors\.TaxError/inductive errors.TaxError/' lean/FffLayoutTax/Types.lean
grep -q 'discriminant isize' lean/FffLayoutTax/Types.lean && { echo "discriminant attribute still present"; exit 1; } || true

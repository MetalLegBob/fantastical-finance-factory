#!/bin/sh
# Rust (pinned copies) -> Charon LLBC -> Aeneas Lean models. Regenerates each model's Types.lean,
# Funs.lean and FunsExternal_Template.lean; never touches the hand-written FunsExternal.lean.
set -eu
cd "$(dirname "$0")/.."
./scripts/check-source.sh
T="$PWD/toolchain/aeneas/bin"
# AMM + tax pure helpers
( cd rust/fff_pure && "$T/charon" cargo --preset=aeneas --dest-file ../../fff_pure.llbc )
"$T/aeneas" -backend lean -namespace fff_pure -split-files -dest lean/FffPure fff_pure.llbc
# Staking reward maths + the update_cumulative handler (verbatim files + anchor_lang stand-in)
( cd rust/fff_staking && "$T/charon" cargo --preset=aeneas --start-from crate::helpers::math --start-from crate::instructions::update_cumulative::handler --start-from crate::instructions::claim::handler --start-from crate::instructions::unstake::handler --start-from crate::instructions::stake::handler --start-from crate::instructions::deposit_rewards::handler --start-from crate::instructions::initialize_stake_pool::handler --opaque crate::helpers::transfer::transfer_checked_with_hook --dest-file ../../fff_staking.llbc )
"$T/aeneas" -backend lean -namespace fff_staking -split-files -dest lean/FffStaking fff_staking.llbc
# AMM pool handlers (verbatim files + anchor_lang/anchor_spl stand-ins with feature `amm`). The
# mint-fee policy check and the two token-transfer CPI helpers are opaque (gaps A*, docs/gap-report.md).
( cd rust/fff_amm && "$T/charon" cargo --preset=aeneas --start-from crate::instructions::swap_sol_pool::handler --start-from crate::instructions::add_liquidity_double_sided::handler --start-from crate::instructions::remove_liquidity_double_sided::handler --start-from crate::instructions::initialize_pool::handler --opaque crate::helpers::mint_policy::validate_amount_preserving_mint --opaque crate::helpers::transfers::transfer_spl --opaque crate::helpers::transfers::transfer_t22_checked --dest-file ../../fff_amm.llbc )
"$T/aeneas" -backend lean -namespace fff_amm -split-files -dest lean/FffAmm fff_amm.llbc
# Epoch tax derivation + Carnage decision (verbatim files + stand-ins; no gaps)
( cd rust/fff_epoch && "$T/charon" cargo --preset=aeneas --start-from crate::helpers \
    --start-from crate::constants::CARNAGE_LOCK_SLOTS --start-from crate::constants::CARNAGE_DEADLINE_SLOTS \
    --dest-file ../../fff_epoch.llbc )
"$T/aeneas" -backend lean -namespace fff_epoch -split-files -dest lean/FffEpoch fff_epoch.llbc
# Epoch state-machine handlers (batch epoch; verbatim files + stand-ins with feature `epoch_sm`).
# The staking CPI and the sha256 seed helper are opaque (gaps E32, E33, docs/batch-epoch.md).
( cd rust/fff_epoch_sm && "$T/charon" cargo --preset=aeneas --start-from crate::instructions::initialize_epoch_state::handler --start-from crate::instructions::activate_epoch_safety::handler --start-from crate::instructions::trigger_epoch_transition --start-from crate::instructions::consume_randomness --start-from crate::instructions::retry_epoch_vrf --start-from crate::instructions::terminal_vrf_fallback::handler --start-from crate::instructions::initialize_arb_config::handler --start-from crate::instructions::update_arb_config::handler --start-from crate::instructions::accept_arb_config_authority::handler --start-from crate::instructions::set_trading_pause::handler --start-from crate::instructions::clear_trading_pause::handler --start-from crate::helpers::vrf --opaque crate::helpers::vrf::epoch_vrf_seed --opaque crate::helpers::staking::finalize_staking_epoch --dest-file ../../fff_epoch_sm.llbc )
"$T/aeneas" -backend lean -namespace fff_epoch_sm -split-files -dest lean/FffEpochSm fff_epoch_sm.llbc
# Name capture: two live handlers bind a local named `state`, which shadows the `state.*`
# namespace in the generated code. Qualify those paths (a rename only; see docs/batch-epoch.md).
perl -pi -e 's/(^|[^.A-Za-z0-9_])state\.(enums|epoch_state|arb_config|carnage_fund_state)\./$1fff_epoch_sm.state.$2./g' lean/FffEpochSm/Funs.lean
# Name clash: Aeneas's `@[discriminant]` attribute declares an anonymous ROOT-level instance
# (`instDiscriminantTokenU8`), which FffEpoch's `Token` (and FffCarnage's `EpochError`) already
# own. Rename the three enums of this model (Lean names only; a rename, see docs/batch-epoch.md).
perl -pi -e 's/\bstate\.enums\.Token\b/state.enums.TokenSm/g; s/\bstate\.enums\.CarnageAction\b/state.enums.CarnageActionSm/g; s/\berrors\.EpochError\b/errors.EpochErrorSm/g' lean/FffEpochSm/Types.lean lean/FffEpochSm/Funs.lean lean/FffEpochSm/FunsExternal_Template.lean
# Carnage (epoch program, batch carnage): verbatim files + its own stand-in copy
# (rust/stand-ins-carnage). The Carnage core and the two execute handlers do not translate yet
# (Aeneas limits, docs/batch-carnage.md); extracted: expire_carnage, the buy cap, the burn
# helper and the ArbConfig validators.
( cd rust/fff_carnage && "$T/charon" cargo --preset=aeneas --start-from crate::instructions::expire_carnage::handler \
    --start-from crate::helpers::carnage_execution::carnage_buy_cap_lamports \
    --start-from crate::helpers::carnage_execution::burn_held_tokens --start-from crate::state::arb_config \
    --dest-file ../../fff_carnage.llbc )
"$T/aeneas" -backend lean -namespace fff_carnage -split-files -dest lean/FffCarnage fff_carnage.llbc
# Carnage only: Aeneas names the `@[discriminant u8]` instance at the root
# (`instDiscriminantCarnageActionU8`), which collides with the same enum in FffEpoch when both
# models are imported together. Drop the attribute here; FffCarnage/FunsExternal.lean (gap C19)
# declares the same instance under the fff_carnage namespace, with the Rust values 0/1/2.
perl -0pi -e 's/\@\[discriminant u8\]\n(inductive state\.enums\.CarnageAction where)/$1/' lean/FffCarnage/Types.lean
# Vote program handlers (verbatim files + anchor_lang stand-in with features `amm` and `vote`).
# Gaps V1-V11 (docs/batch-vote.md); the Tally deserialise in finalize_week stays opaque (DESER).
( cd rust/fff_vote && "$T/charon" cargo --preset=aeneas --start-from crate::instructions::initialize::handler \
    --start-from crate::instructions::cast_vote::handler --start-from crate::instructions::finalize_week::handler \
    --start-from crate::constants::current_week --dest-file ../../fff_vote.llbc )
"$T/aeneas" -backend lean -namespace fff_vote -split-files -dest lean/FffVote fff_vote.llbc
# Tax (batch tax): verbatim files + its own stand-in copy (rust/stand-ins-tax, with an `amm`
# stand-in crate). The taxed swap handlers and split.rs do not translate yet (Aeneas limits,
# docs/batch-tax.md); extracted: the rate selection, the pool classification and calculate_tax.
( cd rust/fff_tax && "$T/charon" cargo --preset=aeneas \
    --start-from crate::state::epoch_state_reader::EpochState::get_tax_bps \
    --start-from crate::helpers::faction_pool_reader::classify_faction_pool \
    --start-from crate::helpers::faction_pool_reader::oriented_reserves \
    --start-from crate::helpers::tax_math::calculate_tax \
    --dest-file ../../fff_tax.llbc )
"$T/aeneas" -backend lean -namespace fff_tax -split-files -dest lean/FffTax fff_tax.llbc
# Conversion vault handlers + transfer hook handlers (verbatim files + stand-ins, feature `amm`).
# The vault's token-CPI helper and the hook's Token-2022 `transferring` check are opaque (gaps V13, H21).
( cd rust/fff_vault && "$T/charon" cargo --preset=aeneas --start-from crate::instructions::convert::handler --start-from crate::instructions::convert_v2::handler --start-from crate::instructions::extract_profit::handler --start-from crate::instructions::initialize::handler --opaque crate::helpers::hook_helper::transfer_t22_checked --dest-file ../../fff_vault.llbc )
"$T/aeneas" -backend lean -namespace fff_vault -split-files -dest lean/FffVault fff_vault.llbc
( cd rust/fff_hook && "$T/charon" cargo --preset=aeneas --start-from crate::instructions::transfer_hook::handler --start-from crate::instructions::add_whitelist_entry::handler --start-from crate::instructions::burn_authority::handler --start-from crate::instructions::initialize_authority::handler --start-from crate::instructions::transfer_authority::handler --opaque crate::instructions::transfer_hook::check_is_transferring --dest-file ../../fff_hook.llbc )
"$T/aeneas" -backend lean -namespace fff_hook -split-files -dest lean/FffHook fff_hook.llbc
# Aeneas writes absolute source paths into some "Source:" comments (stand-in crates). Make them
# repo-relative so the generated files do not depend on, or reveal, the local checkout path.
for f in lean/FffPure/*.lean lean/FffStaking/*.lean lean/FffEpoch/*.lean lean/FffAmm/*.lean lean/FffCarnage/*.lean lean/FffEpochSm/*.lean lean/FffVote/*.lean lean/FffTax/*.lean \
    lean/FffVault/*.lean lean/FffHook/*.lean; do
  case "$f" in */FunsExternal.lean) continue ;; esac
  sed -i '' "s#$PWD/##g" "$f"
done
./scripts/check-gaps.sh

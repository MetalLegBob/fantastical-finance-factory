#!/bin/bash
# Mutation test: apply a sed edit to a THROWAWAY copy of one Rust file (path under rust/), re-extract, rebuild, and
# list which proof files break. A good proof suite breaks on a real bug. Never touches the
# pinned copies. Usage: scripts/mutate.sh <amm_math.rs|tax_math.rs> '<sed expression>'
set -eu
P="$(cd "$(dirname "$0")/.." && pwd)"; FILE="$1"; EXPR="$2"
M=$(mktemp -d /tmp/fff-mut.XXXXXX); trap 'rm -rf "$M"' EXIT
mkdir -p "$M/lean/.lake" "$M/toolchain"
cp -R "$P/rust" "$M/rust"; rm -rf "$M"/rust/*/target "$M"/rust/stand-ins/*/target
cp -R "$P/lean/FffPure" "$P/lean/FffStaking" "$P/lean/FffEpoch" "$P/lean/FffAmm" "$P/lean/FffEpochSm" "$P/lean/FffVote" "$P/lean/FffVault" "$P/lean/FffHook" "$P/lean/FffProofs" "$P/lean/FffProofs.lean" "$P/lean/lakefile.toml" \
  "$P/lean/lean-toolchain" "$P/lean/lake-manifest.json" "$M/lean/"
ln -s "$P/lean/.lake/packages" "$M/lean/.lake/packages"; ln -s "$P/toolchain/aeneas" "$M/toolchain/aeneas"
SRC="$M/rust/$FILE"; cp "$SRC" "$SRC.orig"
sed -i '' "$EXPR" "$SRC"
if cmp -s "$SRC" "$SRC.orig"; then echo "MUTATION DID NOT APPLY"; exit 2; fi
rm "$SRC.orig"; diff "$P/rust/$FILE" "$SRC" | sed 's/^/  /' || true
. "$HOME/.cargo/env"; T="$P/toolchain/aeneas/bin"
( cd "$M/rust/fff_pure" && "$T/charon" cargo --preset=aeneas --dest-file ../../fff_pure.llbc ) >/dev/null 2>&1
"$T/aeneas" -backend lean -namespace fff_pure -split-files -dest "$M/lean/FffPure" "$M/fff_pure.llbc" >/dev/null 2>&1
( cd "$M/rust/fff_staking" && "$T/charon" cargo --preset=aeneas --start-from crate::helpers::math --start-from crate::instructions::update_cumulative::handler --start-from crate::instructions::claim::handler --start-from crate::instructions::unstake::handler --start-from crate::instructions::stake::handler --start-from crate::instructions::deposit_rewards::handler --start-from crate::instructions::initialize_stake_pool::handler --opaque crate::helpers::transfer::transfer_checked_with_hook --dest-file ../../fff_staking.llbc ) >/dev/null 2>&1
"$T/aeneas" -backend lean -namespace fff_staking -split-files -dest "$M/lean/FffStaking" "$M/fff_staking.llbc" >/dev/null 2>&1
( cd "$M/rust/fff_epoch" && "$T/charon" cargo --preset=aeneas --start-from crate::helpers --start-from crate::constants::CARNAGE_LOCK_SLOTS --start-from crate::constants::CARNAGE_DEADLINE_SLOTS --dest-file ../../fff_epoch.llbc ) >/dev/null 2>&1
"$T/aeneas" -backend lean -namespace fff_epoch -split-files -dest "$M/lean/FffEpoch" "$M/fff_epoch.llbc" >/dev/null 2>&1
( cd "$M/rust/fff_amm" && "$T/charon" cargo --preset=aeneas --start-from crate::instructions::swap_sol_pool::handler --start-from crate::instructions::add_liquidity_double_sided::handler --start-from crate::instructions::remove_liquidity_double_sided::handler --start-from crate::instructions::initialize_pool::handler --opaque crate::helpers::mint_policy::validate_amount_preserving_mint --opaque crate::helpers::transfers::transfer_spl --opaque crate::helpers::transfers::transfer_t22_checked --dest-file ../../fff_amm.llbc ) >/dev/null 2>&1
"$T/aeneas" -backend lean -namespace fff_amm -split-files -dest "$M/lean/FffAmm" "$M/fff_amm.llbc" >/dev/null 2>&1
( cd "$M/rust/fff_epoch_sm" && "$T/charon" cargo --preset=aeneas --start-from crate::instructions::initialize_epoch_state::handler --start-from crate::instructions::activate_epoch_safety::handler --start-from crate::instructions::trigger_epoch_transition --start-from crate::instructions::consume_randomness --start-from crate::instructions::retry_epoch_vrf --start-from crate::instructions::terminal_vrf_fallback::handler --start-from crate::instructions::initialize_arb_config::handler --start-from crate::instructions::update_arb_config::handler --start-from crate::instructions::accept_arb_config_authority::handler --start-from crate::instructions::set_trading_pause::handler --start-from crate::instructions::clear_trading_pause::handler --start-from crate::helpers::vrf --opaque crate::helpers::vrf::epoch_vrf_seed --opaque crate::helpers::staking::finalize_staking_epoch --dest-file ../../fff_epoch_sm.llbc ) >/dev/null 2>&1
"$T/aeneas" -backend lean -namespace fff_epoch_sm -split-files -dest "$M/lean/FffEpochSm" "$M/fff_epoch_sm.llbc" >/dev/null 2>&1
perl -pi -e 's/(^|[^.A-Za-z0-9_])state\.(enums|epoch_state|arb_config|carnage_fund_state)\./$1fff_epoch_sm.state.$2./g' "$M/lean/FffEpochSm/Funs.lean"
perl -pi -e 's/\bstate\.enums\.Token\b/state.enums.TokenSm/g; s/\bstate\.enums\.CarnageAction\b/state.enums.CarnageActionSm/g; s/\berrors\.EpochError\b/errors.EpochErrorSm/g' "$M/lean/FffEpochSm/Types.lean" "$M/lean/FffEpochSm/Funs.lean" "$M/lean/FffEpochSm/FunsExternal_Template.lean"
( cd "$M/rust/fff_vote" && "$T/charon" cargo --preset=aeneas --start-from crate::instructions::initialize::handler --start-from crate::instructions::cast_vote::handler --start-from crate::instructions::finalize_week::handler --start-from crate::constants::current_week --dest-file ../../fff_vote.llbc ) >/dev/null 2>&1
"$T/aeneas" -backend lean -namespace fff_vote -split-files -dest "$M/lean/FffVote" "$M/fff_vote.llbc" >/dev/null 2>&1
( cd "$M/rust/fff_vault" && "$T/charon" cargo --preset=aeneas --start-from crate::instructions::convert::handler --start-from crate::instructions::convert_v2::handler --start-from crate::instructions::extract_profit::handler --start-from crate::instructions::initialize::handler --opaque crate::helpers::hook_helper::transfer_t22_checked --dest-file ../../fff_vault.llbc ) >/dev/null 2>&1
"$T/aeneas" -backend lean -namespace fff_vault -split-files -dest "$M/lean/FffVault" "$M/fff_vault.llbc" >/dev/null 2>&1
( cd "$M/rust/fff_hook" && "$T/charon" cargo --preset=aeneas --start-from crate::instructions::transfer_hook::handler --start-from crate::instructions::add_whitelist_entry::handler --start-from crate::instructions::burn_authority::handler --start-from crate::instructions::initialize_authority::handler --start-from crate::instructions::transfer_authority::handler --opaque crate::instructions::transfer_hook::check_is_transferring --dest-file ../../fff_hook.llbc ) >/dev/null 2>&1
"$T/aeneas" -backend lean -namespace fff_hook -split-files -dest "$M/lean/FffHook" "$M/fff_hook.llbc" >/dev/null 2>&1
export PATH="/opt/homebrew/bin:$HOME/.elan/bin:$PATH"
OUT=$(cd "$M/lean" && lake build 2>&1) && { echo "SURVIVED: every proof still builds (bad sign)"; exit 1; }
# Only count it as killed if a PROOF file failed. Any other failure (tool, flag, model) is inconclusive.
BROKEN=$(echo "$OUT" | grep -oE "error: FffProofs/[A-Za-z0-9]+\.lean:[0-9]+:[0-9]+" | sort -u || true)
if [ -z "$BROKEN" ]; then echo "INCONCLUSIVE: build failed outside the proofs:"; echo "$OUT" | grep -E "error" | head -5; exit 3; fi
echo "KILLED. Proof errors at:"; echo "$BROKEN" | sed "s/^/  /"

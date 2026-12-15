#!/bin/bash
# Mutation test for the epoch state-machine model only (batch epoch): apply a sed edit to a
# THROWAWAY copy of one file under rust/fff_epoch_sm/, re-extract FffEpochSm only (same flags
# and rename post-passes as scripts/extract.sh), rebuild the epoch state-machine proofs, and list
# which proof files break. Never touches the pinned copies.
# Usage: scripts/mutate-epoch.sh <path under rust/fff_epoch_sm/> '<sed expression>'
set -eu
P="$(cd "$(dirname "$0")/.." && pwd)"; FILE="$1"; EXPR="$2"
M=$(mktemp -d /tmp/fff-mute.XXXXXX); trap 'rm -rf "$M"' EXIT
mkdir -p "$M/rust" "$M/toolchain"
cp -R "$P/rust/fff_epoch_sm" "$P/rust/stand-ins" "$M/rust/"
rm -rf "$M"/rust/*/target "$M"/rust/stand-ins/*/target
rsync -a --exclude .lake/packages "$P/lean/" "$M/lean/"
ln -s "$P/lean/.lake/packages" "$M/lean/.lake/packages"; ln -s "$P/toolchain/aeneas" "$M/toolchain/aeneas"
SRC="$M/rust/fff_epoch_sm/$FILE"; cp "$SRC" "$SRC.orig"
sed -i '' "$EXPR" "$SRC"
if cmp -s "$SRC" "$SRC.orig"; then echo "MUTATION DID NOT APPLY"; exit 2; fi
rm "$SRC.orig"; diff "$P/rust/fff_epoch_sm/$FILE" "$SRC" | sed 's/^/  /' || true
. "$HOME/.cargo/env"; T="$P/toolchain/aeneas/bin"
( cd "$M/rust/fff_epoch_sm" && "$T/charon" cargo --preset=aeneas \
    --start-from crate::instructions::initialize_epoch_state::handler \
    --start-from crate::instructions::activate_epoch_safety::handler \
    --start-from crate::instructions::trigger_epoch_transition \
    --start-from crate::instructions::consume_randomness --start-from crate::instructions::retry_epoch_vrf \
    --start-from crate::instructions::terminal_vrf_fallback::handler \
    --start-from crate::instructions::initialize_arb_config::handler \
    --start-from crate::instructions::update_arb_config::handler \
    --start-from crate::instructions::accept_arb_config_authority::handler \
    --start-from crate::instructions::set_trading_pause::handler \
    --start-from crate::instructions::clear_trading_pause::handler --start-from crate::helpers::vrf \
    --opaque crate::helpers::vrf::epoch_vrf_seed --opaque crate::helpers::staking::finalize_staking_epoch \
    --dest-file ../../fff_epoch_sm.llbc ) >/dev/null 2>&1 || { echo "INCONCLUSIVE: charon failed"; exit 3; }
"$T/aeneas" -backend lean -namespace fff_epoch_sm -split-files -dest "$M/lean/FffEpochSm" "$M/fff_epoch_sm.llbc" >/dev/null 2>&1 || { echo "INCONCLUSIVE: aeneas failed"; exit 3; }
perl -pi -e 's/(^|[^.A-Za-z0-9_])state\.(enums|epoch_state|arb_config|carnage_fund_state)\./$1fff_epoch_sm.state.$2./g' "$M/lean/FffEpochSm/Funs.lean"
perl -pi -e 's/\bstate\.enums\.Token\b/state.enums.TokenSm/g; s/\bstate\.enums\.CarnageAction\b/state.enums.CarnageActionSm/g; s/\berrors\.EpochError\b/errors.EpochErrorSm/g' "$M/lean/FffEpochSm/Types.lean" "$M/lean/FffEpochSm/Funs.lean" "$M/lean/FffEpochSm/FunsExternal_Template.lean"
export PATH="/opt/homebrew/bin:$HOME/.elan/bin:$PATH"
MODS="FffProofs.EpochHelpers FffProofs.EpochArb FffProofs.EpochSteps FffProofs.EpochSmTax FffProofs.EpochTrace"
OUT=$(cd "$M/lean" && lake build $MODS 2>&1) && { echo "SURVIVED: every epoch state-machine proof still builds (bad sign)"; exit 1; }
BROKEN=$(echo "$OUT" | grep -oE "error: FffProofs/[A-Za-z]+\.lean:[0-9]+:[0-9]+" | sort -u || true)
if [ -z "$BROKEN" ]; then echo "INCONCLUSIVE: build failed outside the proofs:"; echo "$OUT" | grep -E "error" | head -5; exit 3; fi
echo "KILLED. Proof errors at:"; echo "$BROKEN" | sed "s/^/  /"

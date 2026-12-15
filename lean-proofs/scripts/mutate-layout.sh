#!/bin/bash
# Mutation test for the layout batch (target 100). Never touches the pinned copies or the proofs.
#   scripts/mutate-layout.sh <path under rust/fff_tax/> '<sed expression>'
#     Edit a THROWAWAY copy of a pinned Tax reader file, re-extract FffLayoutTax only (as
#     scripts/extract-layout.sh does), rebuild FffProofs.LayoutPool against it, list broken lines.
# KILLED = the proofs no longer build (good); SURVIVED = they still build (bad sign).
set -eu
P="$(cd "$(dirname "$0")/.." && pwd)"; FILE="$1"; EXPR="$2"
export PATH="/opt/homebrew/bin:$HOME/.elan/bin:$PATH"
M=$(mktemp -d /tmp/fff-mutl.XXXXXX); trap 'rm -rf "$M"' EXIT
mkdir -p "$M/rust" "$M/toolchain"
cp -R "$P/rust/fff_tax" "$P/rust/stand-ins-tax" "$M/rust/"
rm -rf "$M"/rust/*/target "$M"/rust/stand-ins-tax/*/target
rsync -a --exclude .lake/packages "$P/lean/" "$M/lean/"
ln -s "$P/lean/.lake/packages" "$M/lean/.lake/packages"; ln -s "$P/toolchain/aeneas" "$M/toolchain/aeneas"
SRC="$M/rust/fff_tax/$FILE"; cp "$SRC" "$SRC.orig"
sed -i '' "$EXPR" "$SRC"
if cmp -s "$SRC" "$SRC.orig"; then echo "MUTATION DID NOT APPLY"; exit 2; fi
rm "$SRC.orig"; diff "$P/rust/fff_tax/$FILE" "$SRC" | sed 's/^/  /' || true
. "$HOME/.cargo/env"; T="$P/toolchain/aeneas/bin"
( cd "$M/rust/fff_tax" && "$T/charon" cargo --preset=aeneas \
    --start-from crate::helpers::faction_pool_reader::read_faction_pool \
    --start-from crate::helpers::pool_reader::read_pool_reserves \
    --start-from crate::helpers::pool_reader::read_pool_mint_a \
    --start-from crate::state::arb_config_reader::ArbConfig \
    --start-from crate::constants::STAKING_BPS --start-from crate::constants::CARNAGE_BPS \
    --start-from crate::constants::TREASURY_BPS --start-from crate::constants::BPS_DENOMINATOR \
    --start-from crate::constants::MICRO_TAX_THRESHOLD \
    --dest-file ../../fff_layout_tax.llbc ) >/dev/null 2>&1 || { echo "INCONCLUSIVE: charon failed"; exit 3; }
"$T/aeneas" -backend lean -namespace fff_layout_tax -split-files -dest "$M/lean/FffLayoutTax" "$M/fff_layout_tax.llbc" >/dev/null 2>&1 || { echo "INCONCLUSIVE: aeneas failed"; exit 3; }
perl -0pi -e 's/\@\[discriminant isize\]\ninductive errors\.TaxError/inductive errors.TaxError/' "$M/lean/FffLayoutTax/Types.lean"
OUT=$(cd "$M/lean" && lake build FffProofs.LayoutPool 2>&1) && { echo "SURVIVED: LayoutPool still builds (bad sign)"; exit 1; }
BROKEN=$(echo "$OUT" | grep -oE "error: FffProofs/[A-Za-z]+\.lean:[0-9]+:[0-9]+" | sort -u || true)
if [ -z "$BROKEN" ]; then echo "INCONCLUSIVE: build failed outside the proofs:"; echo "$OUT" | grep -E "error" | head -5; exit 3; fi
echo "KILLED. Proof errors at:"; echo "$BROKEN" | sed "s/^/  /"

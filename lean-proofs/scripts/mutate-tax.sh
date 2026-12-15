#!/bin/bash
# Mutation test for the Tax batch. Never touches the pinned copies or the proof files.
#   scripts/mutate-tax.sh rust <path under rust/fff_tax/> '<sed expression>'
#     Edit a THROWAWAY copy of a pinned Tax file, re-extract FffTax only, rebuild the Tax proofs
#     (TaxLive, TaxLanes) against it, list which proof lines break.
#   scripts/mutate-tax.sh lean <TaxLanes|TaxLive> '<perl expression>'
#     Edit a throwaway copy of a Tax proof file (a hand transcription or a statement) and check it.
# KILLED = the proofs no longer build (good); SURVIVED = they still build (bad sign).
set -eu
P="$(cd "$(dirname "$0")/.." && pwd)"; MODE="$1"; FILE="$2"; EXPR="$3"
export PATH="/opt/homebrew/bin:$HOME/.elan/bin:$PATH"
M=$(mktemp -d /tmp/fff-mutt.XXXXXX); trap 'rm -rf "$M"' EXIT
if [ "$MODE" = lean ]; then
  SRC="$P/lean/FffProofs/$FILE.lean"; cp "$SRC" "$M/$FILE.lean"
  perl -0pi -e "$EXPR" "$M/$FILE.lean"
  if cmp -s "$SRC" "$M/$FILE.lean"; then echo "MUTATION DID NOT APPLY"; exit 2; fi
  diff "$SRC" "$M/$FILE.lean" | sed 's/^/  /' || true
  OUT=$(cd "$P/lean" && lake env lean "$M/$FILE.lean" 2>&1) && { echo "SURVIVED: still builds (bad sign)"; exit 1; }
  BROKEN=$(echo "$OUT" | grep -oE "$FILE\.lean:[0-9]+:[0-9]+: error" | sort -u || true)
  [ -n "$BROKEN" ] || { echo "INCONCLUSIVE:"; echo "$OUT" | head -5; exit 3; }
  echo "KILLED. Errors at:"; echo "$BROKEN" | sed 's/: error//; s/^/  /'; exit 0
fi
[ "$MODE" = rust ] || { echo "usage: $0 rust|lean ..."; exit 2; }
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
    --start-from crate::state::epoch_state_reader::EpochState::get_tax_bps \
    --start-from crate::helpers::faction_pool_reader::classify_faction_pool \
    --start-from crate::helpers::faction_pool_reader::oriented_reserves \
    --start-from crate::helpers::tax_math::calculate_tax \
    --dest-file ../../fff_tax.llbc ) >/dev/null 2>&1 || { echo "INCONCLUSIVE: charon failed"; exit 3; }
"$T/aeneas" -backend lean -namespace fff_tax -split-files -dest "$M/lean/FffTax" "$M/fff_tax.llbc" >/dev/null 2>&1 || { echo "INCONCLUSIVE: aeneas failed"; exit 3; }
OUT=$(cd "$M/lean" && lake build FffProofs.TaxLive FffProofs.TaxLanes 2>&1) && { echo "SURVIVED: every Tax proof still builds (bad sign)"; exit 1; }
BROKEN=$(echo "$OUT" | grep -oE "error: FffProofs/[A-Za-z]+\.lean:[0-9]+:[0-9]+" | sort -u || true)
if [ -z "$BROKEN" ]; then echo "INCONCLUSIVE: build failed outside the proofs:"; echo "$OUT" | grep -E "error" | head -5; exit 3; fi
echo "KILLED. Proof errors at:"; echo "$BROKEN" | sed "s/^/  /"

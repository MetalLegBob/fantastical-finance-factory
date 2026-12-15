#!/bin/bash
# Mutation test for the Carnage model only (batch carnage): apply a sed edit to a THROWAWAY copy
# of one file under rust/fff_carnage/, re-extract FffCarnage only, rebuild the Carnage proofs, and
# list which proof files break. Never touches the pinned copies.
# Usage: scripts/mutate-carnage.sh <path under rust/fff_carnage/> '<sed expression>'
set -eu
P="$(cd "$(dirname "$0")/.." && pwd)"; FILE="$1"; EXPR="$2"
M=$(mktemp -d /tmp/fff-mutc.XXXXXX); trap 'rm -rf "$M"' EXIT
mkdir -p "$M/rust" "$M/toolchain"
cp -R "$P/rust/fff_carnage" "$P/rust/stand-ins-carnage" "$M/rust/"
rm -rf "$M"/rust/*/target "$M"/rust/stand-ins-carnage/*/target
rsync -a --exclude .lake/packages "$P/lean/" "$M/lean/"
ln -s "$P/lean/.lake/packages" "$M/lean/.lake/packages"; ln -s "$P/toolchain/aeneas" "$M/toolchain/aeneas"
SRC="$M/rust/fff_carnage/$FILE"; cp "$SRC" "$SRC.orig"
sed -i '' "$EXPR" "$SRC"
if cmp -s "$SRC" "$SRC.orig"; then echo "MUTATION DID NOT APPLY"; exit 2; fi
rm "$SRC.orig"; diff "$P/rust/fff_carnage/$FILE" "$SRC" | sed 's/^/  /' || true
. "$HOME/.cargo/env"; T="$P/toolchain/aeneas/bin"
( cd "$M/rust/fff_carnage" && "$T/charon" cargo --preset=aeneas \
    --start-from crate::instructions::expire_carnage::handler \
    --start-from crate::helpers::carnage_execution::carnage_buy_cap_lamports \
    --start-from crate::helpers::carnage_execution::burn_held_tokens --start-from crate::state::arb_config \
    --dest-file ../../fff_carnage.llbc ) >/dev/null 2>&1 || { echo "INCONCLUSIVE: charon failed"; exit 3; }
"$T/aeneas" -backend lean -namespace fff_carnage -split-files -dest "$M/lean/FffCarnage" "$M/fff_carnage.llbc" >/dev/null 2>&1 || { echo "INCONCLUSIVE: aeneas failed"; exit 3; }
perl -0pi -e 's/\@\[discriminant u8\]\n(inductive state\.enums\.CarnageAction where)/$1/' "$M/lean/FffCarnage/Types.lean"
export PATH="/opt/homebrew/bin:$HOME/.elan/bin:$PATH"
MODS=$(cd "$M/lean" && ls FffProofs/Carnage*.lean | sed 's/\.lean$//; s#/#.#')
OUT=$(cd "$M/lean" && lake build $MODS 2>&1) && { echo "SURVIVED: every Carnage proof still builds (bad sign)"; exit 1; }
BROKEN=$(echo "$OUT" | grep -oE "error: FffProofs/[A-Za-z0-9]+\.lean:[0-9]+:[0-9]+" | sort -u || true)
if [ -z "$BROKEN" ]; then echo "INCONCLUSIVE: build failed outside the proofs:"; echo "$OUT" | grep -E "error" | head -5; exit 3; fi
echo "KILLED. Proof errors at:"; echo "$BROKEN" | sed "s/^/  /"

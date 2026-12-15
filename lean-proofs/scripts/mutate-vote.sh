#!/bin/bash
# Mutation test for the Vote crate only: like mutate.sh, but a vote-only edit cannot change the
# other models, so it re-extracts fff_vote alone and reuses the current build cache (lake then
# rebuilds FffVote and everything that imports it). Never touches the pinned copies.
# Usage: scripts/mutate-vote.sh <path under rust/, in fff_vote> '<sed expression>'
set -eu
P="$(cd "$(dirname "$0")/.." && pwd)"; FILE="$1"; EXPR="$2"
case "$FILE" in fff_vote/*) ;; *) echo "only fff_vote files"; exit 2 ;; esac
M=$(mktemp -d /tmp/fff-mutv.XXXXXX); trap 'rm -rf "$M"' EXIT
mkdir -p "$M/lean/.lake" "$M/toolchain" "$M/rust"
cp -R "$P/rust/fff_vote" "$P/rust/stand-ins" "$M/rust/"; rm -rf "$M"/rust/*/target "$M"/rust/stand-ins/*/target
cp -R "$P/lean/FffPure" "$P/lean/FffStaking" "$P/lean/FffEpoch" "$P/lean/FffAmm" "$P/lean/FffVote" "$P/lean/FffProofs" \
  "$P/lean/FffProofs.lean" "$P/lean/lakefile.toml" "$P/lean/lean-toolchain" "$P/lean/lake-manifest.json" "$M/lean/"
cp -R "$P/lean/.lake/build" "$M/lean/.lake/build"
ln -s "$P/lean/.lake/packages" "$M/lean/.lake/packages"; ln -s "$P/toolchain/aeneas" "$M/toolchain/aeneas"
SRC="$M/rust/$FILE"; cp "$SRC" "$SRC.orig"
sed -i '' "$EXPR" "$SRC"
if cmp -s "$SRC" "$SRC.orig"; then echo "MUTATION DID NOT APPLY"; exit 2; fi
rm "$SRC.orig"; diff "$P/rust/$FILE" "$SRC" | sed 's/^/  /' || true
. "$HOME/.cargo/env"; T="$P/toolchain/aeneas/bin"
( cd "$M/rust/fff_vote" && "$T/charon" cargo --preset=aeneas --start-from crate::instructions::initialize::handler --start-from crate::instructions::cast_vote::handler --start-from crate::instructions::finalize_week::handler --start-from crate::constants::current_week --dest-file ../../fff_vote.llbc ) >/dev/null 2>&1 || { echo "INCONCLUSIVE: charon failed"; exit 3; }
"$T/aeneas" -backend lean -namespace fff_vote -split-files -dest "$M/lean/FffVote" "$M/fff_vote.llbc" >/dev/null 2>&1 || { echo "INCONCLUSIVE: aeneas failed"; exit 3; }
export PATH="/opt/homebrew/bin:$HOME/.elan/bin:$PATH"
OUT=$(cd "$M/lean" && lake build 2>&1) && { echo "SURVIVED: every proof still builds (bad sign)"; exit 1; }
BROKEN=$(echo "$OUT" | grep -oE "error: FffProofs/[A-Za-z]+\.lean:[0-9]+:[0-9]+" | sort -u || true)
if [ -z "$BROKEN" ]; then echo "INCONCLUSIVE: build failed outside the proofs:"; echo "$OUT" | grep -E "error" | head -5; exit 3; fi
echo "KILLED. Proof errors at:"; echo "$BROKEN" | sed "s/^/  /"

#!/bin/sh
# Usage: scripts/check-copies.sh <dir>
# Fails unless every pinned copy under rust/ is byte-identical to its source file under <dir>
# (the `from` path in pins.toml, e.g. programs/amm/src/helpers/math.rs). In the public repository
# <dir> is the repository root, so this ties the proofs to its programs/ directory.
set -eu
[ $# -eq 1 ] || { echo "usage: $0 <dir containing programs/>" >&2; exit 2; }
ROOT=$(cd "$1" && pwd)
cd "$(dirname "$0")/.."
pairs=$(sed -nE 's/.*copy = "([^"]+)", *from = "([^"]+)".*/\1 \2/p' pins.toml)
[ -n "$pairs" ] || { echo "FAIL: no copy/from pairs parsed from pins.toml"; exit 1; }
ok=0; n=0
while read -r copy from; do
  n=$((n + 1))
  if [ ! -f "$ROOT/$from" ]; then echo "FAIL $from (missing under $ROOT)"; ok=1
  elif cmp -s "$copy" "$ROOT/$from"; then echo "ok   $copy = $from"
  else echo "FAIL $copy differs from $from"; ok=1; fi
done <<PAIRS
$pairs
PAIRS
echo "$n copies compared with $ROOT"
exit $ok

#!/bin/sh
# Fails unless every copied Rust file listed in pins.toml still hashes to its pinned live-source
# hash. pins.toml is the single list (an earlier version of this script kept its own copy of the
# list, which silently missed newly pinned files).
set -eu
cd "$(dirname "$0")/.."
ok=0; n=0
pairs=$(sed -nE 's/.*copy = "([^"]+)".*sha256 = "([0-9a-f]{64})".*/\1 \2/p' pins.toml)
[ -n "$pairs" ] || { echo "FAIL: no pins parsed from pins.toml"; exit 1; }
while read -r f h; do
  n=$((n + 1))
  if [ ! -f "$f" ]; then echo "FAIL $f (missing)"; ok=1; continue; fi
  got=$(shasum -a 256 "$f" | cut -d' ' -f1)
  if [ "$got" = "$h" ]; then echo "ok   $f"; else echo "FAIL $f ($got)"; ok=1; fi
done <<PAIRS
$pairs
PAIRS
echo "$n pinned files checked"
exit $ok

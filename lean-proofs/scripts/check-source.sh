#!/bin/sh
# Fails unless every file under rust/ is pinned in pins.toml and still hashes to its pin:
#   - copies of live source (`copy = ...`): must equal the live file's hash;
#   - the trusted base (`file = ...` in [trusted_base]): hand-written stand-ins, wiring and build
#     files the proofs trust; pinned so any change to them is a visible pins.toml change.
# pins.toml is the single list (an earlier version of this script kept its own copy of the list,
# which silently missed newly pinned files).
set -eu
cd "$(dirname "$0")/.."

sha256() {
  if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1" | cut -d' ' -f1
  else shasum -a 256 "$1" | cut -d' ' -f1; fi
}

ok=0
check() { # $1 = label, $2 = "file hash" lines
  n=0
  while read -r f h; do
    [ -n "$f" ] || continue
    n=$((n + 1))
    if [ ! -f "$f" ]; then echo "FAIL $f (missing)"; ok=1; continue; fi
    got=$(sha256 "$f")
    if [ "$got" = "$h" ]; then echo "ok   $f"; else echo "FAIL $f ($got)"; ok=1; fi
  done <<PAIRS
$2
PAIRS
  echo "$n $1 checked"
}

copies=$(sed -nE 's/.*copy = "([^"]+)".*sha256 = "([0-9a-f]{64})".*/\1 \2/p' pins.toml)
trusted=$(sed -nE 's/.*[{ ]file = "([^"]+)".*sha256 = "([0-9a-f]{64})".*/\1 \2/p' pins.toml)
[ -n "$copies" ] || { echo "FAIL: no live-source pins parsed from pins.toml"; exit 1; }
[ -n "$trusted" ] || { echo "FAIL: no trusted-base pins parsed from pins.toml"; exit 1; }
check "pinned live-source copies" "$copies"
check "pinned trusted-base files" "$trusted"

# Completeness: every file under rust/ (build output excluded) must be in one of the two lists.
listed=$(printf '%s\n%s\n' "$copies" "$trusted" | cut -d' ' -f1)
unpinned=$(find rust -type d -name target -prune -o -type f -print | sort | while read -r f; do
  printf '%s\n' "$listed" | grep -qxF "$f" || echo "$f"
done)
if [ -n "$unpinned" ]; then
  echo "$unpinned" | sed 's/^/FAIL unpinned: /'; ok=1
else
  echo "every file under rust/ is pinned"
fi
exit $ok

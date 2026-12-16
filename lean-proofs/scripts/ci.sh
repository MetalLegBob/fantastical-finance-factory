#!/bin/sh
# Checks the proofs from a clean Linux machine (x86_64 or aarch64), as the CI job does:
#   1. installs the pinned elan (SHA-256 from pins.toml), which installs lean/lean-toolchain;
#   2. installs the pinned Aeneas release, Lean side only (scripts/setup-toolchain.sh);
#   3. downloads the prebuilt Mathlib cache (lake exe cache get; the Mathlib revision is pinned
#      in lean/lake-manifest.json);
#   4. runs scripts/verify.sh: source and trusted-base hashes, gap fills, escape-hatch scan, full
#      build, axiom audit of every theorem.
# Needs curl, git and tar. Uses ~11 GB of disk.
set -eu
cd "$(dirname "$0")/.."
[ "$(uname -s)" = Linux ] || { echo "ci.sh is for Linux; on macOS follow the README" >&2; exit 1; }
case "$(uname -m)" in
  x86_64|aarch64) ARCH=$(uname -m) ;;
  *) echo "unsupported architecture: $(uname -m)" >&2; exit 1 ;;
esac

export PATH="$HOME/.elan/bin:$PATH"
if ! command -v elan >/dev/null 2>&1; then
  V=$(sed -nE 's/^elan = "([^"]+)".*/\1/p' pins.toml)
  A="elan-$ARCH-unknown-linux-gnu.tar.gz"
  want=$(sed -nE "s/.*name = \"$A\".*sha256 = \"([0-9a-f]{64})\".*/\1/p" pins.toml)
  [ -n "$V" ] && [ -n "$want" ] || { echo "FAIL: no elan pin for $A in pins.toml" >&2; exit 1; }
  T=$(mktemp -d)
  curl -fsSL -o "$T/$A" "https://github.com/leanprover/elan/releases/download/$V/$A"
  got=$(sha256sum "$T/$A" | cut -d' ' -f1)
  [ "$got" = "$want" ] || { echo "SHA-256 mismatch for $A: $got" >&2; exit 1; }
  echo "ok   $A"
  tar -xzf "$T/$A" -C "$T"
  "$T/elan-init" -y --default-toolchain none --no-modify-path
  rm -rf "$T"
fi

FFF_SKIP_RUST=1 ./scripts/setup-toolchain.sh
(cd lean && lake exe cache get)
./scripts/verify.sh

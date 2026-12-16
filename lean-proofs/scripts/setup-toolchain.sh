#!/bin/sh
# Downloads the pinned Aeneas + Charon release into toolchain/aeneas and checks each archive's
# SHA-256 against pins.toml. Platforms: macOS arm64, Linux x86_64, Linux aarch64.
# Set FFF_SKIP_RUST=1 to skip the pinned Rust nightly: it is needed only by scripts/extract.sh
# (Rust -> Lean), not to check the proofs (scripts/verify.sh).
set -eu
cd "$(dirname "$0")/.."
TAG=$(sed -nE 's/^release = "([^"]+)".*/\1/p' pins.toml)
[ -n "$TAG" ] || { echo "FAIL: no [aeneas] release in pins.toml" >&2; exit 1; }
case "$(uname -s)-$(uname -m)" in
  Darwin-arm64)  AENEAS=aeneas-macos-aarch64.tar.gz; LEANLIB=lean-build-aeneas-arm64-apple-darwin24.6.0.tar.gz ;;
  Linux-x86_64)  AENEAS=aeneas-linux-x86_64.tar.gz;  LEANLIB=lean-build-aeneas-x86_64-unknown-linux-gnu.tar.gz ;;
  Linux-aarch64) AENEAS=aeneas-linux-aarch64.tar.gz; LEANLIB=lean-build-aeneas-aarch64-unknown-linux-gnu.tar.gz ;;
  *) echo "unsupported platform: $(uname -s)-$(uname -m)" >&2; exit 1 ;;
esac
sha256() {
  if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1" | cut -d' ' -f1
  else shasum -a 256 "$1" | cut -d' ' -f1; fi
}
pin() { # the pinned SHA-256 of asset $1, from pins.toml
  h=$(sed -nE "s/.*name = \"$1\".*sha256 = \"([0-9a-f]{64})\".*/\1/p" pins.toml)
  [ -n "$h" ] || { echo "FAIL: no pin for $1 in pins.toml" >&2; exit 1; }
  echo "$h"
}
D=toolchain/aeneas
mkdir -p "$D/dl" "$D/bin" "$D/lean"
fetch() {
  want=$(pin "$1")
  [ -f "$D/dl/$1" ] || curl -fL -o "$D/dl/$1" "https://github.com/AeneasVerif/aeneas/releases/download/$TAG/$1"
  got=$(sha256 "$D/dl/$1")
  [ "$got" = "$want" ] || { echo "SHA-256 mismatch for $1: $got" >&2; exit 1; }
  echo "ok   $1"
}
fetch "$AENEAS"
fetch "$LEANLIB"
[ -x "$D/bin/aeneas" ] || tar -xzf "$D/dl/$AENEAS" -C "$D/bin"
# The prebuilt Lean library goes where lake expects the Aeneas package's build output.
if [ ! -d "$D/bin/backends/lean/.lake/build/lib" ]; then
  mkdir -p "$D/bin/backends/lean/.lake/build"
  tar -xzf "$D/dl/$LEANLIB" -C "$D/bin/backends/lean/.lake/build"
fi
if [ "${FFF_SKIP_RUST:-0}" = 1 ]; then
  echo "toolchain ready (Lean side only; Rust nightly skipped): $("$D/bin/aeneas" -version)"
else
  RUST=$(sed -nE 's/^rust_for_charon = "([^"]+)".*/\1/p' pins.toml)
  rustup toolchain install "$RUST" --profile minimal -c rustc-dev -c llvm-tools -c rust-src -c miri
  echo "toolchain ready: $("$D/bin/aeneas" -version) / charon $("$D/bin/charon" version)"
fi

#!/bin/sh
# Downloads the pinned Aeneas + Charon release (macOS arm64) into toolchain/aeneas, checks SHA-256.
set -eu
cd "$(dirname "$0")/.."
TAG=nightly-2026.12.14-b89ab1e
D=toolchain/aeneas
mkdir -p "$D/dl" "$D/bin" "$D/lean"
fetch() {
  [ -f "$D/dl/$1" ] || curl -fL -o "$D/dl/$1" "https://github.com/AeneasVerif/aeneas/releases/download/$TAG/$1"
  got=$(shasum -a 256 "$D/dl/$1" | cut -d' ' -f1)
  [ "$got" = "$2" ] || { echo "SHA-256 mismatch for $1: $got" >&2; exit 1; }
}
fetch aeneas-macos-aarch64.tar.gz 4010869075a5644a9ef77c7d7833d8f9bf2e06b79eca74fd56bd24731d98dc85
fetch lean-build-aeneas-arm64-apple-darwin24.6.0.tar.gz 394e46ac7a1ddb82a879590ccb631b1ab16661807f96da997e4da4b6a32fad58
[ -x "$D/bin/aeneas" ] || tar -xzf "$D/dl/aeneas-macos-aarch64.tar.gz" -C "$D/bin"
# The prebuilt Lean library goes where lake expects the Aeneas package's build output.
if [ ! -d "$D/bin/backends/lean/.lake/build/lib" ]; then
  mkdir -p "$D/bin/backends/lean/.lake/build"
  tar -xzf "$D/dl/lean-build-aeneas-arm64-apple-darwin24.6.0.tar.gz" -C "$D/bin/backends/lean/.lake/build"
fi
rustup toolchain install nightly-2026-11-25 --profile minimal -c rustc-dev -c llvm-tools -c rust-src -c miri
echo "toolchain ready: $("$D/bin/aeneas" -version) / charon $("$D/bin/charon" version)"

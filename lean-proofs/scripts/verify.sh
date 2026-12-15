#!/bin/sh
# One command to re-check everything: source hashes, gap fills, full Lean build, and the axiom
# audit. Fails if any theorem depends on anything beyond Lean's three standard axioms.
set -eu
cd "$(dirname "$0")/.."
./scripts/check-source.sh
./scripts/check-gaps.sh
export PATH="/opt/homebrew/bin:$HOME/.elan/bin:$PATH"
cd lean
# Escape hatches, in the proofs, the hand-written fills AND the generated models (the Aeneas
# template, which declares the gaps as axioms by design, is not a build root and is excluded).
SCAN="FffProofs FffProofs.lean FffPure/FunsExternal.lean FffStaking/FunsExternal.lean \
  FffPure/Types.lean FffPure/Funs.lean FffStaking/Types.lean FffStaking/Funs.lean FffEpoch \
  FffAmm/FunsExternal.lean FffAmm/Types.lean FffAmm/Funs.lean \
  FffEpochSm/FunsExternal.lean FffEpochSm/Types.lean FffEpochSm/Funs.lean \
  FffCarnage/FunsExternal.lean FffCarnage/TypesExternal.lean FffCarnage/Types.lean FffCarnage/Funs.lean \
  FffVote/FunsExternal.lean FffVote/Types.lean FffVote/Funs.lean \
  FffTax/FunsExternal.lean FffTax/Types.lean FffTax/Funs.lean \
  FffVault/FunsExternal.lean FffVault/Types.lean FffVault/Funs.lean \
  FffHook/FunsExternal.lean FffHook/Types.lean FffHook/Funs.lean \
  FffLayoutTax/FunsExternal.lean FffLayoutTax/Types.lean FffLayoutTax/Funs.lean \
  FffLayoutAmm/Types.lean FffLayoutAmm/Funs.lean"
if grep -rnE '\bsorry\b|\badmit\b|^[[:space:]]*(@\[[^]]*\][[:space:]]*)*(private |protected )?axiom\b|native_decide|implemented_by|\bextern\b|\bunsafe\b|skipKernelTC|ofReduceBool' $SCAN \
  | grep -v 'sorryAx` or any'; then
  echo "FAIL: sorry/admit/axiom/native_decide/kernel bypass found"; exit 1
fi
OUT=$(lake build 2>&1) || { echo "$OUT" | grep -E "error" ; echo "FAIL: build"; exit 1; }
# Run the audit file directly, so a cached build cannot hide its output.
AUD=$(lake env lean FffProofs/Axioms.lean 2>&1) || { echo "$AUD" | grep error; echo "FAIL: audit"; exit 1; }
echo "$AUD" | grep "axioms" | sed 's/.*info: //'
WANT=$(grep -c '^#print axioms' FffProofs/Axioms.lean)
GOT=$(echo "$AUD" | grep -cE "depends on axioms|does not depend on any axioms" || true)
[ "$WANT" = "$GOT" ] || { echo "FAIL: audit printed $GOT results for $WANT theorems"; exit 1; }
# Every listed axiom must be one of Lean's three standard axioms (a subset is fine).
BAD=$(echo "$AUD" | grep "depends on axioms" | sed 's/.*depends on axioms: \[//; s/\].*//' | tr ',' '\n' \
  | sed 's/^ *//' | grep -vxE 'propext|Classical.choice|Quot.sound' || true)
[ -z "$BAD" ] || { echo "FAIL: unexpected axioms"; exit 1; }
echo "audited $GOT theorems"
echo "OK: all theorems proven from the standard axioms only"

#!/bin/sh
# Fails if Aeneas emitted an axiom (in any model's FunsExternal_Template.lean) that the model's
# hand-written FunsExternal.lean does not define (as a `def`, or as an `opaque` constant).
set -eu
cd "$(dirname "$0")/../lean"
fail=0
for m in FffPure FffStaking FffEpoch FffAmm FffCarnage FffEpochSm FffVote FffTax FffVault FffHook FffLayoutTax FffLayoutAmm; do
  if [ ! -f "$m/FunsExternal_Template.lean" ]; then echo "no gaps  $m"; continue; fi
  for n in $(awk '/^axiom/{getline nxt; split($0,a," "); if (a[2]=="") {split(nxt,b," "); print b[1]} else print a[2]}' "$m/FunsExternal_Template.lean"); do
    if grep -qE "^(def|opaque) ($n|fff_staking\.$n|fff_amm\.$n|fff_carnage\.$n|fff_vote\.$n|fff_tax\.$n|fff_layout_tax\.$n)( |$)|^(def|opaque) $n$" "$m/FunsExternal.lean"; then echo "filled  $m $n"; else echo "MISSING $m $n"; fail=1; fi
  done
  if grep -qE "^axiom" "$m/FunsExternal.lean"; then echo "AXIOM in $m/FunsExternal.lean"; fail=1; fi
done
# Carnage model: its one external TYPE (TypesExternal_Template.lean) must be filled too.
for n in $(awk '/^axiom/{print $2}' FffCarnage/TypesExternal_Template.lean); do
  if grep -qE "^def $n( |$)" FffCarnage/TypesExternal.lean; then echo "filled  FffCarnage (type) $n"; else echo "MISSING FffCarnage (type) $n"; fail=1; fi
done
if grep -qE "^axiom" FffCarnage/TypesExternal.lean; then echo "AXIOM in FffCarnage/TypesExternal.lean"; fail=1; fi
exit $fail

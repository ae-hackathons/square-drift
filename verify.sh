#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lake build
report=$(lake env lean -DwarningAsError=true SquareDrift.lean)
printf '%s\n' "$report"
for name in exact_test one_sign rare band superlinear minimum_le minimum_rate no_linear
do
  printf '%s\n' "$report" | grep -Fxq "'SquareDrift.$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
done
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe)([^[:alnum:]_]|$)' SquareDrift.lean SquareDrift/*.lean; then
  echo 'Review flagged source.' >&2
  exit 1
fi
echo 'Eight declarations checked. Only the three listed standard axioms occur.'

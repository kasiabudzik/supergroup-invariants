#!/bin/sh
set -eu
cd "$(dirname "$0")/.."

# Prefer a local Lean distribution if present, otherwise use the installed Lake.
toolchain=$(cat lean-toolchain)
bin="$PWD/.lake/lean-${toolchain##*:v}/bin"
if [ -x "$bin/lake" ]; then export PATH="$bin:$PATH"; fi

if [ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]; then
  lake exe cache get
fi
if [ "$#" -eq 1 ] && [ -f "berele-proof/$1" ]; then set -- "berele-proof/$1"; fi
if [ "$#" -gt 0 ]; then exec lake env lean -DwarningAsError=true "$@"; fi

lake build BereleProof
lake env lean -DwarningAsError=true --stdin <<'LEAN'
import Poincare
import Checks
#print axioms Berele.jozefiak_pragacz
#print axioms Berele.jozefiak_pragacz_sum
#print axioms Berele.jozefiak_pragacz_div
#print axioms Berele.hook_vanishing
#print axioms Berele.characterTable_frobenius
#print axioms Berele.CharacterTable.eq_frobenius
#print axioms Berele.hook_pairing_frobenius
#print axioms Berele.budzik_frobenius
#print axioms Berele.multiplicity_sum_frobenius
#print axioms Berele.coeff_P'_frobenius
#print axioms Berele.poincare_difference_frobenius
#print axioms Berele.poincare_ordinary_frobenius
#print axioms Berele.poincare_sum_frobenius
#print axioms Berele.avg_eq_contour
#print axioms Berele.avg_kernel
#print axioms Berele.hook_pairing
#print axioms Berele.typical_diagonal
#print axioms Berele.budzik
#print axioms Berele.multiplicity_sum
#print axioms Berele.coeff_cauchyProduct
#print axioms Berele.poincare_difference
#print axioms Berele.poincare_ordinary
#print axioms Berele.poincare_sum
#print axioms Berele.degree_zero
#print axioms Berele.degree_one
LEAN

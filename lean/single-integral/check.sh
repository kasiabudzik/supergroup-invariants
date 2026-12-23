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
if [ "$#" -eq 1 ] && [ -f "single-integral/$1" ]; then set -- "single-integral/$1"; fi
if [ "$#" -eq 1 ] && [ -f "../$1" ]; then set -- "../$1"; fi
if [ "$#" -gt 0 ]; then exec lake env lean -DwarningAsError=true "$@"; fi

lake build SingleIntegral
lake env lean -DwarningAsError=true --stdin <<'LEAN'
import ContourOrders
import SingleProduct
#print axioms Interlaced.det_rect
#print axioms Interlaced.rect_pair
#print axioms Interlaced.omitted_zero
#print axioms Interlaced.ordinary_extra
#print axioms Interlaced.D_reduced
#print axioms Interlaced.adjoint_letters
#print axioms Interlaced.balanced_eq_original
#print axioms Interlaced.Z_balanced
#print axioms Interlaced.Z_unequal
#print axioms Interlaced.Z_product
#print axioms Interlaced.Z_product_explicit
#print axioms Interlaced.poincare_product
#print axioms Interlaced.product_eq_sum
#print axioms Interlaced.density_expansion
#print axioms Interlaced.coeff_singleIntegral
#print axioms Interlaced.Z_single
#print axioms Interlaced.Z_single_explicit
#print axioms Interlaced.poincare_single
#print axioms Interlaced.single_eq_sum
#print axioms Interlaced.vacuum
#print axioms Interlaced.one_product_vacuum
#print axioms Interlaced.paired_of_first_two
#print axioms Interlaced.contour_iff
LEAN

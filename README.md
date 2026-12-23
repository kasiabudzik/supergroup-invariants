# Supergroup invariants in Lean

[Theorem index](#theorem-index) · [Verification](#verification) · [Papers and citation](#papers-and-citation) · [Contributing](#contributing)

This repository contains Lean 4 proofs of two formulas for the partition function (or index) that counts $U(N|M)$ supergroup invariants.

The unitary supergroup acts on a collection of supermatrices by simultaneous conjugation. A **supergroup invariant** is a polynomial in the matrix entries that is unchanged by this action. The invariants counted here are polynomials in supertraces of matrix products:

```math
X=\begin{pmatrix} A & B \\ C & D \end{pmatrix},
\qquad
\mathrm{Str}(X)=
\begin{cases}
\mathrm{Tr}(A)-\mathrm{Tr}(D), & X \text{ even},
\\ \mathrm{Tr}(A)+\mathrm{Tr}(D), & X \text{ odd}.
\end{cases}
```

- **[Berele’s proof of Budzik’s conjecture](lean/berele-proof/README.md).** Budzik’s formula is a finite sum of Molien–Weyl integrals with the even and odd eigenvalues on separate circles. Each successive term has one fewer eigenvalue of each kind. Berele uses hook Schur functions to prove a difference identity for the multiplicities, then recovers the sum by telescoping.
- **[A new (unpublished) single-integral formula](lean/single-integral/README.md).** When the even rank is at least the odd rank, we pair each odd eigenvalue with an even one and integrate over all the eigenvalues on interlaced contours. The proof recovers Budzik’s sum by deforming the contours and computing the residues.

Both formal proofs were written by **Astra 6.3** using [Mathlib](https://github.com/leanprover-community/mathlib4).

## Theorem index

The two proofs share one [Lean project](lean/README.md). The guide in [`lean/berele-proof/`](lean/berele-proof/README.md#corollaries) describes the four corollaries and the differences from Berele’s argument. The guide in [`lean/single-integral/`](lean/single-integral/README.md#main-theorem) gives the integrand, normalization and contour prescription.

| Result | Lean declaration |
|---|---|
| Multiplicity difference identity | [`Berele.budzik_frobenius`](lean/berele-proof/Berele.lean#L106-L109) |
| Finite sum for the Poincaré series | [`Berele.poincare_sum_frobenius`](lean/berele-proof/Poincare.lean#L97-L100) |
| Single integral for arbitrary cycle weights | [`Interlaced.Z_product`](lean/single-integral/SingleProduct.lean#L244-L250) |
| Equality of the two integral formulas | [`Interlaced.product_eq_sum`](lean/single-integral/SingleProduct.lean#L271-L275) |
| Classification of contour orders at equal ranks | [`Interlaced.contour_iff`](lean/single-integral/ContourOrders.lean#L101-L103) |

## Verification

Install [Git](https://git-scm.com/) and [Elan](https://github.com/leanprover/elan), the Lean toolchain manager. After cloning the repository, open a terminal in its root directory. Run either command independently or both in sequence.

```sh
./lean/berele-proof/check.sh
./lean/single-integral/check.sh
```

On a fresh installation, the scripts download [Lean 4.37.0-rc2](lean/lean-toolchain) and the precompiled [Mathlib dependencies](lean/lake-manifest.json). The single-integral script automatically builds the Berele modules it needs. Subsequent runs reuse unchanged modules.

Both scripts treat warnings as errors. Look for `Build completed successfully` followed by the axiom dependencies. These are the expected lines for the two main theorems.

```text
'Berele.budzik_frobenius' depends on axioms: [propext, Classical.choice, Quot.sound]
'Interlaced.Z_product' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Papers and citation

The [`papers/`](papers/) directory contains the two preprints below.

- Kasia Budzik, [Supergroup Invariants and the Brane/Negative Brane Expansion](papers/Budzik-2025-2509.20451.pdf), [arXiv:2509.20451v1](https://arxiv.org/abs/2509.20451v1) (2025), equation (7).
- Allan Berele, [Invariants of Superalgebras as Complex Integrals](papers/Berele-2025-2511.19361.pdf), [arXiv:2511.19361v2](https://arxiv.org/abs/2511.19361v2) (2025), §§3–4.

Cite Budzik for the conjecture and Berele for its proof. For the single-integral formula or the Lean formalizations, cite the GitHub repository [kasiabudzik/supergroup-invariants](https://github.com/kasiabudzik/supergroup-invariants).

## Contributing

For mathematical questions or corrections, open a GitHub issue with the relevant equation or Lean declaration. For build failures, include your operating system, the command you ran and the first error message. Before submitting a change, run both verification scripts.

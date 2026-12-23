# Lean proofs

| Directory | Result | Main theorem |
|---|---|---|
| [`berele-proof`](berele-proof/README.md) | Berele’s proof of Budzik’s conjecture and the resulting finite sum of contour integrals for the Poincaré series | [`budzik_frobenius`](berele-proof/Berele.lean#L106-L109) |
| [`single-integral`](single-integral/README.md) | A single integral over interlaced contours for the partition function with arbitrary cycle weights | [`Z_product`](single-integral/SingleProduct.lean#L244-L250) |

## Verify the proofs

Install [Git](https://git-scm.com/) and [Elan](https://github.com/leanprover/elan). From the repository root, run either command independently or both in order.

```sh
./lean/berele-proof/check.sh
./lean/single-integral/check.sh
```

Each script downloads the Mathlib cache as needed, builds its target with warnings treated as errors and prints the axiom dependencies of the main results. Each result should depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Lake project

To build a proof without printing its axiom dependencies, run the corresponding command from `lean/`.

```sh
lake build BereleProof
lake build SingleIntegral
```

The [default target](lakefile.toml) is `BereleProof`. Lake automatically builds the Berele modules imported by `SingleIntegral` and reuses unchanged modules on subsequent runs.

The Lean version is pinned in [`lean-toolchain`](lean-toolchain) and the Mathlib revision in [`lake-manifest.json`](lake-manifest.json).

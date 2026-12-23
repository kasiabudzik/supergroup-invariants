# Lean formalization of Berele’s proof of Budzik’s conjecture

This formalization covers the main proof of [Budzik’s conjecture](https://arxiv.org/pdf/2509.20451v1#page=1) in §§3–4 of [Berele, *Invariants of Superalgebras as Complex Integrals*](https://arxiv.org/pdf/2511.19361v2), including equations (1)–(5).

## Main theorem

For partitions $\lambda,\mu$ of $n$, let $\gamma^\lambda_{\mu,\mu}$ be the Kronecker coefficient giving the multiplicity of the irreducible $S_n$-character $\chi^\lambda$ in the tensor square of $\chi^\mu$. For nonnegative integers $k,\ell$, set

```math
m_\lambda(k,\ell)
= \sum_{\substack{\mu\vdash n \\ \mu_{k+1}\leq \ell}}
  \gamma^\lambda_{\mu,\mu}.
\qquad\text{(1)}
```

The sum runs over partitions $\mu$ in the $(k,\ell)$-hook. The partition $\lambda$ is arbitrary.

Lean defines the Kronecker coefficients in (1) by the character formula

```math
\gamma^\lambda_{\mu,\mu}
= \frac{1}{n!}\sum_{\sigma\in S_n}
  \chi^\lambda(\sigma)\chi^\mu(\sigma)^2.
\qquad\text{(1a)}
```

Fix $R\gt 1$. Write $m_\lambda'(k,\ell)$ for the integral of the hook Schur function $HS_\lambda$ in Berele’s equation (2), with $k$ contours of radius $R$ and $\ell$ unit circles.

**Contour integral and normalization**

For $x_1,\ldots,x_k$ and $y_1,\ldots,y_\ell$, let $Z_0$ consist of all ratios $x_i/x_j$ and $y_a/y_b$, including the diagonal terms. Let $Z_1$ consist of all ratios $x_i/y_a$ and $y_a/x_i$. Both alphabets retain multiplicities. With all circles oriented counterclockwise,

```math
m'_\lambda(k,\ell)
= \frac{1}{k!\,\ell!}
\oint_{|y_a|=1}\oint_{|x_i|=R}
HS_\lambda(Z_0;Z_1)\,\Delta(x,y)
\prod_{i=1}^{k}\frac{dx_i}{2\pi\mathrm{i}\,x_i}
\prod_{a=1}^{\ell}\frac{dy_a}{2\pi\mathrm{i}\,y_a},
\qquad\text{(2)}
```

where

```math
\Delta(x,y)
= \frac{\displaystyle\prod_{i\ne j}(1-x_i/x_j)
        \prod_{a\ne b}(1-y_a/y_b)}
       {\displaystyle\prod_{i,a}(1+x_i/y_a)(1+y_a/x_i)}.
\qquad\text{(2a)}
```

**Theorem (Budzik’s conjecture).** For all $k,\ell\gt 0$ and every partition $\lambda$,

```math
m'_\lambda(k,\ell)
= m_\lambda(k,\ell)-m_\lambda(k-1,\ell-1).
\qquad\text{(2b)}
```

Berele proves that the integral selects precisely the summands in (1) for which the diagram of $\mu$ contains the $k\times\ell$ rectangle. These are the diagrams in the $(k,\ell)$-hook that lie outside the $(k-1,\ell-1)$-hook.

## Corollaries

Berele states Corollary 1 in [equation (3)](https://arxiv.org/pdf/2511.19361v2#page=4) and Corollaries 2 and 4 in [equations (4) and (5)](https://arxiv.org/pdf/2511.19361v2#page=5), respectively. Corollary 3 is the unnumbered identity immediately preceding equation (5).

**Corollary 1 (Multiplicities).** For all $k,\ell\geq 0$,

```math
m_\lambda(k,\ell)
= \sum_{i=0}^{\min(k,\ell)} m'_\lambda(k-i,\ell-i).
\qquad\text{(3)}
```

This follows by telescoping (2b). In the last term, at least one dimension is zero, so the rectangle is empty and every diagram in the hook contributes.

Let $t$ and $w$ be finite alphabets of even and odd variables, respectively. The Poincaré series $P$ and the series $P'$ of contour integrals have the hook Schur expansions

```math
\begin{aligned}
P_{k,\ell}(t;w) &= \sum_\lambda m_\lambda(k,\ell)\,HS_\lambda(t;w),
\\ P'_{k,\ell}(t;w) &= \sum_\lambda m'_\lambda(k,\ell)\,HS_\lambda(t;w).
\end{aligned}
\qquad\text{(3a)}
```

Both sums run over all partitions. When $w$ is empty, the hook Schur functions reduce to ordinary Schur functions and we omit $w$ from the notation.

**Corollary 2 (Ordinary Poincaré series).** For all $k,\ell\geq 0$,

```math
P_{k,\ell}(t)
= \sum_{i=0}^{\min(k,\ell)} P'_{k-i,\ell-i}(t).
\qquad\text{(4)}
```

For dimensions $(N+K,K)$, reversing the order of summation in (4) gives the character formulation of Budzik’s equation (7).

**Corollary 3 (Difference of Poincaré series).** For all $k,\ell\gt 0$,

```math
P'_{k,\ell}(t;w)
= P_{k,\ell}(t;w)-P_{k-1,\ell-1}(t;w).
\qquad\text{(4a)}
```

**Corollary 4 (Poincaré series with even and odd variables).** For all $k,\ell\geq 0$,

```math
P_{k,\ell}(t;w)
= \sum_{i=0}^{\min(k,\ell)} P'_{k-i,\ell-i}(t;w).
\qquad\text{(5)}
```

## Scope of the formalization

Lean defines $\chi^\lambda$ by Frobenius’s coefficient formula and proves that these class functions are orthonormal. Lean also proves the Józefiak–Pragacz identity for hook Schur functions and uses it to establish the [main theorem and Corollary 1](Berele.lean#L106-L115). [Corollaries 2–4](Poincare.lean#L79-L100) are proved as identities of formal power series in total degree.

The following identifications lie outside the formalization.

- **Characters.** By [Theorem 5.15.1](https://math.mit.edu/~etingof/reprbook.pdf#page=126) of Etingof et al., the coefficient defining $\chi^\lambda(\sigma)$ is the trace of $\sigma$ on the Specht module of shape $\lambda$. Thus the inner product of $\chi^\lambda$ with $(\chi^\mu)^2$ gives the Kronecker coefficient in (1).

- **Supertrace invariants.** Budzik defines $Z_{N\mid M}^+$ in [equations (5)–(6)](https://arxiv.org/pdf/2509.20451v1#page=1) as a Molien–Weyl integral with Berezinian weight. For finitely many even adjoint fields, a change of variables gives $P_{N,M}'(t)$. The identification of $P$ with the Hilbert series of the algebra generated by supertraces of words in generic even and odd matrices follows from Berele’s [Theorems 7, 9 and 12](https://doi.org/10.1016/j.jalgebra.2005.08.003) and his [discussion following Problem 4a](https://arxiv.org/pdf/1010.4316#page=5).

## Differences from Berele’s paper

| Step | Berele | Lean formalization |
|---|---|---|
| Józefiak–Pragacz identity | Cited | Proved |
| Typical orthogonality | Cited from earlier work | Proved directly |
| Lemmas 8–9 | Degree estimates and contour deformation | Inverse coordinates and the holomorphic mean-value theorem |
| Lemma 7 | Explicitly treats the first partition being atypical | Proves both cases using transposition |

**Typographical errors in Berele’s paper ([v2](https://arxiv.org/pdf/2511.19361v2))**

- [Page 5](https://arxiv.org/pdf/2511.19361v2#page=5). The skew Schur factor in the definition of $HS_\lambda$ should be $s_{\lambda'/\mu'}(Y)$, as in [equation (5.11)](https://arxiv.org/pdf/1110.0263#page=27) of Wan and Wang.
- [Pages 4](https://arxiv.org/pdf/2511.19361v2#page=4) and [8](https://arxiv.org/pdf/2511.19361v2#page=8). The definition of $\Delta$ gives mixed poles at $x_i=-y_j$. The sentence below (2) omits the minus sign, and the mixed factors in (6) and (7) should have plus signs.
- [Page 9](https://arxiv.org/pdf/2511.19361v2#page=9). The first line of the expansion of $P'$ should use $m_\lambda'$ in place of $m_\lambda$.

## Verify the proof

With [Git and Elan installed](../README.md#verify-the-proofs), run the following command from this directory.

```sh
./check.sh
```

The script builds `BereleProof` and prints the axiom dependencies of the main results. Each result should depend only on `propext`, `Classical.choice` and `Quot.sound`.

## References

- Kasia Budzik, [Supergroup Invariants and the Brane/Negative Brane Expansion](https://arxiv.org/pdf/2509.20451v1#page=1), arXiv:2509.20451v1 (2025), equation (7).
- Allan Berele, [Invariants of Superalgebras as Complex Integrals](https://arxiv.org/abs/2511.19361v2), arXiv:2511.19361v2 (2025), §§1–4.
- Pavel Etingof et al., [Introduction to Representation Theory](https://math.mit.edu/~etingof/reprbook.pdf#page=126), *Student Mathematical Library* **59**, AMS, 2011.
- Allan Berele and Amitai Regev, [On the codimensions of the verbally prime P.I. algebras](https://doi.org/10.1007/BF02761648), *Israel Journal of Mathematics* **91** (1995), 239–247.
- Allan Berele, [Colength sequences for Kemer algebras](https://doi.org/10.1016/j.jalgebra.2005.08.003), *Journal of Algebra* **293** (2005), 155–166, especially pp. 157–159.
- Allan Berele, [Computing super matrix invariants](https://arxiv.org/pdf/1010.4316#page=5), *Advances in Applied Mathematics* **48** (2012), 273–289, Problem 4a and the paragraph that follows.

# Lean formalization of a single contour integral for $Z_{N\mid M}$

For $N\ge M$, [Budzik’s equation (7)](https://arxiv.org/pdf/2509.20451v1#page=1) expresses $Z_{N\mid M}$ as a sum of $M+1$ integrals of different ranks. This formalization gives a **single integral over the original $N+M$ eigenvalues**. It uses the [Lean proof of Berele’s character formula](../berele-proof/README.md) to identify the integral with the generating series of multiplicities.

## Main theorem

Let $N\ge M\ge 0$ be integers. Pair $u_j$ with $v_j$ for $1\le j\le M$. The remaining $N-M$ variables are $u_{M+1},\ldots,u_N$.

Write $a_m$ for the $m$-th power sum of the single-letter index $f$. For an index in fugacities $q_1,\ldots,q_s$ with the usual power-sum convention,

```math
a_m=f(q_1^m,\ldots,q_s^m),\qquad m\ge 1.
\qquad\text{(1)}
```

Lean allows arbitrary complex values of $a_m$. The formal variable $X$ counts letters, so a cycle of length $m$ contributes $X^m a_m$. For one even letter of weight $q$, this is $(Xq)^m$. The grading by $X$ is implicit in (4).

**Character definition of the partition function**

For a partition $\lambda$ of $n$, let $\chi^\lambda$ be the class function on $S_n$ defined by [Frobenius’s coefficient formula](../berele-proof/Frobenius.lean#L47-L49). The [multiplicity](../berele-proof/Berele.lean#L20-L22) is

```math
m_\lambda(N,M)
=\sum_{\substack{\mu\vdash n\\\mu_{N+1}\le M}}
\frac{1}{n!}\sum_{\sigma\in S_n}
\chi^\lambda(\sigma)\chi^\mu(\sigma)^2.
\qquad\text{(1a)}
```

The hook condition applies to $\mu$. Lean [defines the partition function](Interlaced.lean#L12-L18) by

```math
Z_{N\mid M}[f]
=\sum_{n\ge 0}X^n\sum_{\lambda\vdash n}m_\lambda(N,M)
\frac{1}{n!}\sum_{\sigma\in S_n}\chi^\lambda(\sigma)
\prod_{c\in\mathrm{Cycles}(\sigma)}a_{|c|}.
\qquad\text{(2)}
```

The product includes the cycles of length one.

Take counterclockwise circles centered at zero. The paired radii interlace in the order

```math
0\lt |u_1|\lt |v_1|\lt \cdots\lt |u_M|\lt |v_M|.
\qquad\text{(3)}
```

All unpaired $u$ variables lie on one common circle outside the pairs. If $M$ is zero, any positive common radius suffices.

**Theorem (Single integral).** On these contours, the following [identity](SingleProduct.lean#L243-L250) holds coefficientwise in total degree for every sequence of cycle weights.

```math
\begin{aligned}
Z_{N\mid M}[f]
&=\frac{1}{(N-M)!\,M!}
\oint \prod_{i=1}^{N}\frac{du_i}{2\pi\mathrm{i}\,u_i}
      \prod_{j=1}^{M}\frac{dv_j}{2\pi\mathrm{i}\,v_j}
\\ &\quad\times\prod_{\substack{M\lt a,b\le N\\a\ne b}}
       \left(1-\frac{u_a}{u_b}\right)
       \prod_{a=M+1}^{N}\prod_{i=1}^{M}
       \frac{1-u_a/u_i}{1-u_a/v_i}
\\ &\quad\times\prod_{1\le i\lt j\le M}
       \frac{(u_i-u_j)(v_i-v_j)}{(u_i-v_j)(v_i-u_j)}
       \prod_{j=1}^{M}\frac{1}{(1-u_j/v_j)(1-v_j/u_j)}
\\ &\quad\times B_{N-M}(u,v)\,\mathrm{PE}\!\left[
f\left(\sum_{i=1}^N u_i-\sum_{j=1}^M v_j\right)
\left(\sum_{i=1}^N u_i^{-1}-\sum_{j=1}^M v_j^{-1}\right)
\right].
\end{aligned}
\qquad\text{(4)}
```

For [unequal ranks](SingleProduct.lean#L237-L241) $N\gt M$, the numerator is

```math
B_{N-M}(u,v)
=\prod_{j=1}^{M}
\left(1-(N-M+j)+(N-M+j)\frac{u_j}{v_j}\right).
\qquad\text{(4a)}
```

When both ranks are $K$, the second line of (4) is one, the normalization is $1/K!$, and the [numerator](SingleProduct.lean#L218-L220) is

```math
B_0(u,v)
=\prod_{j=1}^{K}\left(1+j-j\frac{v_j}{u_j}\right)
+\prod_{j=1}^{K}\left(1-j+j\frac{u_j}{v_j}\right)-1.
\qquad\text{(4b)}
```

For $K\gt 0$, using (4a) unchanged at equal ranks would [give zero](FlagVacuum.lean#L217-L239) for the coefficient of $X^0$ on (3). The empty partition in (2) contributes one.

For any $\varepsilon\gt 0$, an [explicit choice of contours](SingleProduct.lean#L252-L258) is

```math
\begin{aligned}
|u_j|&=1+(2j-1)\varepsilon,\qquad |v_j|=1+2j\varepsilon
&& (1\le j\le M),
\\ |u_a|&=1+(2M+1)\varepsilon && (M\lt a\le N).
\end{aligned}
\qquad\text{(5)}
```

## Proof of the general formula

Fix the coefficient of $X^n$ and leave the cycle weights $a_m$ arbitrary. When a $u$ and a $v$ coincide, their contributions to every power sum in the plethystic exponential cancel. The proof writes the paired factors using [Cauchy determinants](FlagDensity.lean#L124-L128) and uses this cancellation to [compute the residues](FlagCrossing.lean#L30-L54) as the circles move past one another.

Moving one pair at a time gives a recurrence with an extra term in which one diagonal factor is missing. For unequal ranks, we [move the remaining positive variables to a common circle](Unpaired.lean#L156-L195). In the determinant expansion, exchanging the variable of the missing factor with an unpaired variable [reverses the sign](Alternating.lean#L159-L190) and preserves the measure. The extra term therefore integrates to zero. At equal ranks there is no unpaired variable, and [the three terms in (4b) cancel this contribution](FlagIteration.lean#L102-L123).

After normalization, one integral remains for each pair of ranks $(N-M+r,r)$ with $0\le r\le M$. In each integral the two sets of circles are separated. Lean proves this reduction for [unequal ranks](SingleProduct.lean#L136-L175) and [equal ranks](Interlaced.lean#L107-L111). Applying [Berele’s multiplicity identity](../berele-proof/Berele.lean#L112-L115) to the character expansion (2) gives [the same sum](Interlaced.lean#L207-L218) in every degree. This proves (4).

**Relation to Budzik’s formula.** [Budzik](https://arxiv.org/pdf/2509.20451v1#page=1) expresses the same partition function as a sum of integrals on separated contours,

```math
Z_{N\mid M}[f]
=\sum_{r=0}^{M}Z^+_{N-M+r\mid r}[f].
\qquad\text{(6)}
```

The contour argument above proves that the single integral in (4) equals the sum of all $M+1$ integrals in (6). Lean [states the finite-alphabet case](SingleProduct.lean#L263-L275) in [Berele’s notation](../berele-proof/Poincare.lean#L16-L25), with $P$ for the full series and $P'$ for the separated integrals.

## Contour orders at equal ranks

**Proposition.** Suppose the circles are centered at zero and have pairwise distinct positive radii. The equal-rank formula holds for every sequence of cycle weights if and only if the radii occur in the order

```math
0\lt |u_{\sigma(1)}|\lt |v_{\sigma(1)}|\lt \cdots
  \lt |u_{\sigma(K)}|\lt |v_{\sigma(K)}|,\qquad \sigma\in S_K.
\qquad\text{(7)}
```

Each pair retains its [original integer weight](FlagAction.lean#L80-L81) in (4b). The [proof of necessity](ContourOrders.lean#L82-L98) uses only the vacuum and the coefficient of degree one for a single even letter. The [classification](ContourOrders.lean#L98-L119) concerns equal ranks. For unequal ranks, (3) with the common outer circle gives a sufficient prescription.

## Scope of the formalization

Lean defines the [single integral](SingleProduct.lean#L12-L24) as a normalized Haar average over the eigenvalue circles. It integrates each coefficient of the [plethystic exponential](Interlaced.lean#L20-L25) in (4) separately. Each coefficient involves only finitely many $a_m$, so the theorem requires no bounds on the moduli of the fugacities. Specializing $X$ to one requires a convergence argument or a fugacity grading for which each coefficient receives only finitely many contributions.

The identifications with Specht characters and the Hilbert series of the supertrace algebra are [external to the Berele formalization](../berele-proof/README.md#scope-of-the-formalization).

<details>
<summary>Proof steps and Lean declarations</summary>

| Step | Lean proof |
|---|---|
| Factor the balanced density and cancel common factors | [`D_reduced` and `density_expansion`](FlagDensity.lean#L132-L186) |
| Prove the balanced formula and identify the two forms of the density under the integral | [`Z_single`](Interlaced.lean#L221), [`balanced_eq_original`](SingleProduct.lean#L207-L215) |
| Account for the shift by $N-M$ in (4a) | [`flag_unpaired`](FlagIteration.lean#L79-L90) |
| Evaluate the determinant with power and Cauchy columns | [`det_rect`](Rectangular.lean#L101), [`rect_pair`](Rectangular.lean#L190) |
| Move the unpaired circles to the common positive radius | [`move_extra`](Unpaired.lean#L156-L195) |
| Prove cancellation and the factorial normalization | [`omitted_zero`](Alternating.lean#L159), [`ordinary_extra`](Alternating.lean#L235) |
| Prove (4) in both cases | [`Z_balanced`](SingleProduct.lean#L218), [`Z_unequal`](SingleProduct.lean#L237), [`Z_product`](SingleProduct.lean#L244) |
| Specialize the plethystic exponential in (4) to finite alphabets | [`adjoint_letters`](Interlaced.lean#L124) |
| Test contour orders in degrees zero and one | [`vacuum`](FlagVacuum.lean#L198), [`unit_vacuum`](FlagMatching.lean#L146), [`reverse_one`](FlagFirst.lean#L103) |

</details>

## Verify the proof

With [Git and Elan installed](../README.md#verify-the-proofs), run the following command from this directory.

```sh
./check.sh
```

The script builds `SingleIntegral`, including the required Berele modules, and prints the axiom dependencies of the main results. Each result should depend only on `propext`, `Classical.choice` and `Quot.sound`.

## References

- Kasia Budzik, [Supergroup Invariants and the Brane/Negative Brane Expansion](https://arxiv.org/pdf/2509.20451v1#page=1), arXiv:2509.20451v1 (2025), equations (5)–(7).
- Allan Berele, [Invariants of Superalgebras as Complex Integrals](https://arxiv.org/pdf/2511.19361v2#page=5), arXiv:2511.19361v2 (2025), equations (4)–(5) and Theorem 1.

# Nested-cluster theorem, prior work and reproducible evidence

## Mathematical claims and priority

| Statement | Direct predecessor and assumptions | Difference tested in this release |
|---|---|---|
| Sharp fixed-moment mass from a Gram matrix; rank-one subtraction and positive quadrature | Simon (2008), Theorem 9.2, gives the normalized-square extremum for the Christoffel function. Di Dio and Schmüdgen study maximal atom masses in a moment cone. Markov moment theory and canonical quadrature are classical. [Simon](https://arxiv.org/abs/0806.1528) · [di Dio and Schmüdgen](https://doi.org/10.1016/j.jmaa.2022.126066) · [Schmüdgen §10.5](https://doi.org/10.1007/978-3-319-64546-9) | Used as tools. The elementary Gram formula for fully specified moments does not establish how an error box in raw kinetic readings changes those moments when separations and weights degenerate. |
| Inverse powers of cluster scale in moment coordinates | Akinshin, Goldman and Yomdin, Theorems 5.1–5.2, pp. 16–18 of the linked v5 PDF, give the rescaled Prony error parallelepiped and shifted bounds for a fixed-order signal in moment space. [Original article](https://doi.org/10.1090/mcom/3571) · [Versioned paper](https://arxiv.org/pdf/1701.04058) | Moment-coordinate error amplification, the existence of several scales and the fixed-order Prony framework all precede this study. Our competitors can use arbitrary support and the target is the greatest possible mass at a specified rate. |
| Dependence on pairwise node distances, cluster conditioning and componentwise spectra | Batenkov, Diederichs, Goldman and Yomdin (2021), Theorems 2.2–2.3, PDF pp. 5–6, compare the Fourier Vandermonde spectrum with separate clusters and estimate single-cluster singular values for a controlled spacing ratio. Kunis and Nagel establish bounds involving products of inverse distances within a cluster for multivariate Vandermonde matrices. Batenkov and Goldman, Theorem 7.1, give Fourier singular-value scaling for a clustered configuration. [Batenkov et al.](https://arxiv.org/pdf/1909.01927) · [Kunis–Nagel](https://arxiv.org/abs/1907.07119) · [Batenkov–Goldman](https://arxiv.org/pdf/2107.09326) | Products of gaps and losses of conditioning have substantial prior art. The present harmonic combination of squared gap products includes an anchor-to-node distance and physical weights. It determines both a raw-error transition and the correctly normalized maximal anchor mass; there is a design-dependent sharp constant. |
| Positive point-source resolution | Liu and Ammari (2023) treat positive Fourier point sources and recovery of locations and amplitudes near collisions. [Published paper](https://doi.org/10.1093/imaiai/iaad048) | Fixed source recovery is a different statistical/geometric target from the ability of an unrestricted alternative to assign a mass at a prescribed rate. |
| Candidate contribution | Previous project: common-scale Christoffel hierarchy at fixed relative nodes and weights. | Arbitrarily nested coalescence **toward one interior center**, arbitrary shrinking positive weights, fixed finite nonuniform Laplace readings, unrestricted positive competitors. Explicit mass scale 1/S, tolerance scale d², sharp normalized profile and uniform O(H) absolute remainder for S times the hidden mass. The finite alternating-vertex and uniqueness theorem follows using Brouwer continuity in a well-conditioned moment chart. An h¹⁰ example with a full interval remainder certificate and a vanishing-weight h⁵ example demonstrate losses of the single-gap even-power rule. |

The predecessor search included alternative formulations as interpolation, optimal quadrature, nodewise conditioning, Fourier super-resolution and maximal masses in truncated moment problems. It did not establish historical first use of every particular gap product or eliminate all multilingual literature on canonical moment representations. The priority claim should be assessed on the conjunction of the deterministic raw-box experiment, mass observable, normalization, sharp coefficient and unrestricted physical recovery.

## Proof checks and counterexamples

- Plain Taylor expansion to order 2r with O(H^(2r+1)) residual fails for deep nesting. The six-row example has critical tolerance of order H^10, so the ordinary H^7 bound is too large. Hermite interpolation at the actual true nodes replaces this remainder by a multiple of the annihilator squared.
- Unscaled Lagrange bases can have arbitrarily poor conditioning. Scaling by sqrt of the node weight and d rather than D bounds the top-column coupling by 2H, also when S tends to infinity. Kernel normalization at sqrt(S) is essential; the final error in mass is O(H/S).
- Anchored quadrature root separation need not be uniform. The existence proof uses the rank-one moment kernel and its simple real roots for each configuration; uniformly bounded monic coefficients after division by H control location. Square-box exact recovery uses a continuous Brouwer map, requiring no uniform inverse bound for the raw node Jacobian.
- Infinite-rate components are covered by the upper certificate. Finite interior roots construct the lower extremizers in the specified regime.
- At a true node D vanishes and the formula has no prescribed meaning. A cluster approaching the physical rate zero on its own width scale can place algebraic quadrature roots outside the physical interval. Several clusters whose centers remain separated, and a complete tree of intermediate plateaux for arbitrary nesting, lie outside this theorem.
- As eta/d² tends to zero, monotonicity and the bounded-parameter theorem imply SA tends to zero. If eta/d² diverges, there can be further transitions. The displayed two-plateau example proves one such intermediate region with a separate quadratic majorant.
- A mere assumption that a rescaled noise ratio converges supplies no rate for its convergence. The uniform O(H) is measured against the formula evaluated at the actual ratio. Replacing it by its limiting ratio introduces the additional error of that replacement.

## Re-run

From the project root, execute each of the following with Python 3. No numerical packages are needed.

~~~text
python cluster/check_nested.py
python cluster/check_remainder.py
python cluster/check_vanishing.py
~~~

The first and third programs compute each vertex by exact rational Gram elimination and independently via the kernel of the augmented nodes with one Sherman–Morrison downdate. Both certify residual support in (0,1) and prove the global upper bound by checking the coefficient signs of the squared polynomial. Complete numerators and denominators are retained in the JSON output. The interval program proves positivity on every scale in (0,1/32] with integer polynomial coefficients and a Möbius substitution. Its largest certificate degree is 150.

## Formal coverage

ExponentialZeros.lean contains eight declarations. It proves interlacing Rolle nodes, the exponential normalization and its derivative, the distinct-zero bound, its finite-set version, the simple-plus-double contact count, exclusion of other zeros once the double roots exhaust the budget, and extension of local Hermite-certificate nonnegativity to the whole real axis. Its last theorem assumes an interval of local nonnegativity with positive endpoints containing the double roots. The manuscript derives that local sign by Hermite divided differences. The construction of those interpolants, the normalized Gram perturbation, quadrature, Brouwer recovery and the finite integer-polynomial checks are not encoded in this Lean module. Lean 4.19.0 compiled the source with warnings as errors, using only propext, Classical.choice and Quot.sound. See lean-cluster.log and the integrated project report.

# Independent semantic cross-check of manuscript Theorems 2 and 3

The reference is the frozen Git tag `phase5-v1` at `874472594df6c24b4c758ad11d8ecc5aaca261a2`, sections/transitions.tex, labels `cl:nested` and `thm:multicenter`. Theorem 3 has a descriptive heading. The two displayed theorem statements and formulas match the frozen version. The proof dependency and build logs record kernel acceptance separately.

## Theorem 2, an unresolved cluster

| Manuscript clause | Lean encoding and correspondence |
|---|---|
| Fixed sampling grid and widths | `T2.Theorem2Statement` fixes positive integers $r,n$ with $2r\le n$, a positive central rate, distinct increasing positive times, positive widths, and two endpoints of a compact positive interval for $\xi$. Increasing index order chooses a labeling of the finite observations. Different measurements and their widths can be relabeled together. |
| Moving reference configuration | The constants precede $x,w,z,\eta,H$. The sites are injective, the query differs from every site, and the positive weights sum to one. Lean permits any positive upper bound $H$ for all the displacements. Taking their maximum gives exactly the radius in the manuscript. The conditions $k+x_i,k+z\ge0$ hold automatically for $H<k$. No lower bound on a moving weight or gap appears. |
| Geometry and design | `T2.cardinalAt` is the cardinal quotient evaluated off all reference sites, where its denominator is nonzero. `massScale` is $1/S$ and `gapScale` is $D^2/S$, with the harmonic expression proved by `gapScale_eq_harmonic`. `T2.design` takes the infimum over subsets of cardinality $2r$. Its denominator separates the omitted time-zero factor $t_j$. There is a nonempty finite set of subsets and `T2Bounds.designRealized` proves attainment. |
| Sharp error and supremum | The leading term is $\omega\xi/(1+\xi)$. One pair of constants bounds the absolute error by $C_{\rm err}\omega H$. `sSup (T2.massValues ...)` is over all finite-physical-rate probability laws. The additional upper inequality quantifies over every `fits` law and thus also covers the compactified endpoint. The formal witness establishes a lower inequality of the same order for an actual feasible probability measure. |
| Finite recovery | A witness support has at most $r+1$ distinct sites, all in $(0,1]$, contains the query, carries the entire measure, and has strictly positive query mass. The proposition allows zero weight at a redundant listed site. Removing such sites gives exactly the same law and preserves the stated cardinality bound. An exact maximum or a unique optimizer at irregular times would be a stronger claim than the displayed Theorem 2. |

A direct nondegenerate family takes $r=1, x_1=0,w_1=1,z=H>0$, fixed $k>0$, and any admissible fixed grid. Then $\omega=1, d^2=H^2$. Given any fixed positive transition value $q$, take $\eta=qH^2/C$ with the strictly positive grid coefficient $C$. This realizes $\xi=q$ for arbitrarily small $H$. The reference distribution itself is feasible at each positive tolerance. The adjacent exact alternating-corner corollary has its own statement and assumptions.

## Theorem 3, separated reference rates

| Manuscript clause | Lean encoding and correspondence |
|---|---|
| Time grid and physical domain | With $X=\exp(-\tau K)$, a positive sampling interval turns the $j$-th reading into the $j$-th ordinary moment. `T3.UnitRate` is the closed survival interval. `T3.feasible` quantifies over Borel probability measures on that interval, including arbitrarily spread or continuous competitors and an endpoint atom at zero. |
| Uniform hypotheses | `T3.FullStatement` fixes $r,a,b,M,c,l,u$, then chooses the coupling radius and the second-order constant. The widths are inside the data quantifier, allowing them to vary subject to $0\le\sigma_j\le M$ and $c\le\sigma_{2r}$. The moving weights are strictly positive with no prescribed lower bound. The reference sites and query range over the closed inner interval; the optimizer is proved to live in the open physical interval. The paper's inner interval can be taken to have positive length, since distinct sites and a distinct query rule out a singleton. |
| Scale and orientation | `T3.S` is $1/\omega$, `d2` is $D^2/S$, and `normalizedGeometry` proves the normalization of `leverage` and size of the scaled cardinal coefficients. The supremum in `coupling` is a maximum over the nonempty finite index set. `corrected` retains the signed factor $z-x_i$, the same $C_i/C$, and the factor $2f(\xi)^2$ in the paper. Zero-width rows are allowed. |
| Exact vertex and mass | The positive optimizing measure attains all raw moments through degree $2r$, with negative perturbations at odd indices and positive perturbations at even indices. `T3.gram` uses those actual moments in the power basis. The result includes nonzero determinant, so totalized matrix inversion in Lean never substitutes for invertibility. The anchor singleton mass equals the reciprocal quadratic form, and the absolute error in $S\,A$ is bounded by $K\epsilon^2$. |
| Attainment and uniqueness | The conclusion provides $r+1$ distinct strictly interior sites, strictly positive weights normalized to one, and equality to the explicit atomic measure; index zero is the query. Every feasible probability measure satisfies the mass bound; every competitor attaining it equals that atomic measure. This is uniqueness of the law. Enumerating its non-anchor atoms in a different order gives the same law. |

For an explicit transition family take $r=1,x_1=1/2,w_1=1,z=1/2+h,\sigma_1=\sigma_2=1$ and $0<h<1/4$. One obtains $S=1,d^2=h^2,C=2,\pi_1=1,\epsilon=h$. The choice $\eta=h^2/2$ gives $\xi=1$ for every member. The sharp signed formula reduces to $S A=1/2-h/4+O(h^2)$. These two examples are hand calculations checking the scale and nonemptiness of the domains.

## Physical rates, the infinite endpoint and readings

The independent module `RateCoordinates.lean` checks the substitutions used in both statements for every positive $\tau$.

- `physicalEquiv` gives a measurable bijection from $[0,\infty)$ to $(0,1]$ with inverse $-\log X/\tau$. Rate zero maps to survival one.
- `mapForwardPhysical` and `mapInversePhysical` prove both pushforward round trips and support claims for arbitrary Borel measures. The inverse theorem assumes concentration on $[0,1]$ and zero mass at $\{0\}$, exactly the physical condition in Theorem 2.
- `observedIntegral` transports the exponential readings at arbitrary times using the exponent $t/\tau$. `consecutiveMoment` specializes to integer moment order. `atomMass` preserves each queried singleton mass.
- The compactified upper bound in Theorem 2 includes laws with survival mass at zero. The recovery witness avoids it. Theorem 3 optimizes on the compact domain and attains its bound on a strictly interior finite support.

The audited statements concern fixed sampling designs, fixed numbers of reference components, strictly positive reference weights, and the stated local transition regimes. They allow the weights and gaps to tend to zero within those regimes. The hypotheses make no assertion for a zero reference weight, duplicated reference sites, or a query coinciding with a reference site. These are excluded configurations in the source theorems as well.

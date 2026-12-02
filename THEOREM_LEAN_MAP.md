# Manuscript theorems and Lean declarations

The table maps the three main theorems of the revised manuscript to the 1.1.0 software release. Their source labels trace back to Git tag `phase5-v1` at `874472594df6c24b4c758ad11d8ecc5aaca261a2`. Each acceptance declaration has the complete named proposition as its type, with configuration assumptions quantified inside the proposition. The added trial-energy module is mapped below.

| Manuscript theorem | Full proposition | Acceptance declaration |
|---|---|---|
| 1. Finite-error resolution, `thm:face` | `T1.Main` | [CompleteFirst.paperTheorem1](formal/CompleteFirst.lean) |
| 2. Resolution at the finest cluster scale, `cl:nested` | `T2.Theorem2Statement` | [CompleteSecond.paperTheorem2](formal/CompleteSecond.lean) |
| 3. Separated rates and the first correction, `thm:multicenter` | `T3.FullStatement` | [CompleteThird.paperTheorem3](formal/CompleteThird.lean) |

[PaperCore.verified](formal/PaperCore.lean) has type `T1.Main ∧ T2.Theorem2Statement ∧ T3.FullStatement`. Its proof consists of the three acceptance declarations in the table. The full statements are in [T1.lean](formal/T1.lean), [T2.lean](formal/T2.lean) and [T3.lean](formal/T3.lean).

## 1. Finite-error resolution

| Clause in the paper | Lean objects and evidence |
|---|---|
| Arbitrary finite positive sampling times, asymmetric closed bands, closed physical target | `T1.Main` quantifies over all strictly increasing positive grids and every box with ordered endpoints. `T1.physicalTarget` identifies the compact closure of the physical event. `T1.feasible` includes every Borel probability with compatible moment vector. `T1.moments_mem_body` and `T1.body_realized` link feasibility to the compact moment body. |
| Compact maximum attained with at most $n+1$ atoms and matching minimum cost over signed certificates | The first branch constructs a probability law in $n+1$ atomic slots and coefficients dominating the indicator everywhere. It proves equality of reward and cost and compares them separately to every feasible law and every certificate. `CompleteFirst.atomicReward` and `CompleteFirst.normalizedWeights` give the displayed sums. `T1.matching_certifies`, `T1.interior_finite_error_resolution` and `BoundarySigns.complete` enter the acceptance proof. |
| Physical supremum for interior-intersecting boxes, including exact readings | The same branch produces a feasible finite physical law within each positive tolerance of the compact optimum. An equivalence characterizes physical attainment by a compact optimizer with zero endpoint mass. Interior refers to the moment body. |
| Boundary-only boxes; incompatible boxes | `T1.boundary_local_data` and `BoundarySigns.complete` construct the matching signed certificate for a boundary-only box. `T1.boundary_unique` gives a unique compact feasible law for that entire box. `T1.boundary_physical_criterion` makes the endpoint feasibility test explicit. `T1.infeasibility` excludes every compatible law for a disjoint box. |

For one observation at time one the moment body is $[0,1]$. Exact readings $1/2$ and $1$, and a box $[2,3]$, illustrate the interior, boundary and infeasible alternatives. [Detailed semantic audit of Theorem 1](formal/SEMANTIC_T1.md)

## 2. Resolution at the finest cluster scale

| Clause in the paper | Lean objects and evidence |
|---|---|
| Geometry, arbitrary fixed grid, design coefficient and finite relative transition window | `T2.Theorem2Statement` fixes $r,n,k_*,t,\sigma,l,u$ before choosing error and radius constants. `T2.massScale` and `T2.gapScale` encode $\omega$ and $d^2$. `T2.gapScale_eq_harmonic` gives the equivalent gap product. `T2.design`, `T2.design_isGreatest` and `T2Bounds.designRealized` identify the optimal linearized design value with the subset formula. |
| Uniform sharp leading law $A=\omega[f(\xi)+O(H)]$ | The first conclusion bounds the absolute difference between the physical supremum and $\omega f(\xi)$ by $C_{\rm err}\omega H$. The constants precede all moving sites, weights, query and tolerance. `T2Gram.uniformMeasuredSolution` supplies the finite-dimensional estimate independent of shrinking gaps and weights. `T2.recover_supremum` combines the two bounds on the original observation class. |
| Compact upper bound for every law | `CompleteSecond.universalUpper` quantifies over every compact feasible measure, including one with an atom at the infinite-rate endpoint. `T2Bounds.uniformMeasuredCertificate` and `T2Bounds.relativeUpperOnNodes` connect the exponential certificate to the sharp grid cost. |
| Physical distribution realizing the lower estimate | `T2Primal.uniformPolynomial`, `T2Primal.recoverFinite` and `T2Primal.physicalLower` lead to an actual feasible probability measure carried on at most $r+1$ positive survival values, with strictly positive mass at the query. Theorem 2 promises attainment of the *lower estimate*. The stronger alternating-corner corollary for certain irregular designs is a separately numbered claim. |

[T2Nonvacuity.realized](formal/T2Nonvacuity.lean) supplies a family for each positive $r$, radius and transition value on a design of positive coefficient. It constructs the physical reference law and checks all readings at zero error. For $r=1$, unit reference weight, zero centered reference displacement, and query $H$, the exact scales are $\omega=1$ and $d^2=H^2$. Taking $\eta=qH^2/C$ fixes $\xi=q>0$ at arbitrarily small $H$.

## 3. Separated rates and the first correction

| Clause in the paper | Lean objects and evidence |
|---|---|
| Consecutive readings, moving weights and widths, fixed interior interval and compact transition window | `T3.FullStatement` fixes $r,a,b,M,c,l,u$, then chooses $\delta,K$, then quantifies over the configuration. Positive weights sum to one. Each width may vanish except the highest measured width, which has a fixed positive lower bound. `T3.normalizedGeometry` proves the leverage normalization and coupling estimates. |
| Physical extremal distribution with its exact raw moments | `T3.attainedReproducer` constructs a minimizing coordinate and proves its reproducing identity. `T3.uniformRecoveryWindow` supplies a strictly positive last coefficient and enough localization for all residual roots. `CompleteThird.realization` invokes `RealNodes.anchoredRecovery` and `PhysicalLaw.fromQuadrature` to obtain a probability on the query and exactly $r$ additional distinct interior sites, each with positive mass. All $2r$ raw moments have the indicated alternating deviations. |
| Exact anchor mass and uniqueness among all competitors | `T3.christoffelFromQuadrature` proves nonsingularity of the raw moment matrix and the reciprocal quadratic-form identity. `T3.uniqueOptimizerFromVertex` fixes the full law whenever a competitor attains the optimal singleton mass. Reordering the non-query nodes leaves that law unchanged. |
| Signed first correction and uniform second-order error | `T3.weightedBlockEstimates` identifies the signed contraction; `T3.uniformVariationalResolution` bounds the normalized minimum. `CompleteThird.realization` proves $S A$ equals that minimum. `Acceptance3.fullOfRecovery` combines these results, giving $|S A-\mathrm{corrected}|\le K\epsilon^2$ for the explicit `T3.corrected`, with $S=1/\omega$. |

For $r=1$, take $x_1=1/2,\ z=1/2+h$, unit weight and both widths one. Then $d^2=h^2,\ \epsilon=h,\ C=2$, so $\eta=h^2/2$ realizes $\xi=1$ throughout the shrinking family. [Detailed semantic audit of Theorems 2 and 3](formal/SEMANTIC_CROSSCHECK.md)

## Coordinates and scope

The finite-rate state space and the survival interval $(0,1]$ are measurably equivalent for every $\tau>0$. `RateCoordinates.mapForwardPhysical` and `RateCoordinates.mapInversePhysical` establish the round trips for measures. `RateCoordinates.atomMass` transports query masses, and `RateCoordinates.observedIntegral` and `RateCoordinates.consecutiveMoment` transport the readings. The compact model additionally permits survival zero. [Rate-coordinate proofs](formal/RateCoordinates.lean)

The two-reading specialization in the appendix has its own exact proof, [TwoReadings.rawUniformOneRate](formal/TwoReadings.lean), including its signed remainder. The acceptance declarations concern the three labeled main results. Appendix corollaries, numerical examples, computations on experimental data and questions of priority have separate evidentiary status.

## Proposition 4 and the normalized trial energy

Proposition 4 (`lem:trial-energy`) uses the tangent space $W=e^\perp$ to the affine constraint. Three lemmas in [TrialEnergy.lean](research/TrialEnergy.lean) check the following steps.

| Declaration | Inputs and conclusion |
|---|---|
| `TrialEnergy.exactDrop` | Given a symmetric bilinear form, a displacement $d\in W$, and stationarity of $u+d$ against $W$, the corrected energy equals the trial energy minus $B(d,d)$. |
| `TrialEnergy.minimumOnSlice` | Given a point stationary against $W$ and a quadratic form nonnegative on $W$, every admissible further displacement $h$ raises the energy by $B(h,h)$. |
| `TrialEnergy.residualBound` | From $c>0$ and the scalar premises $c t^2\le E\le s t$, the proof obtains $0\le E\le s^2/c$. |

In the manuscript's proof of `eq:trial-remainder`, coercivity on the finite-dimensional space $W$ makes the compressed operator $T$ invertible. Setting $d=-T^{-1}a$ gives the stationarity premise and identifies $B(d,d)=a^\top T^{-1}a$. Coercivity and Cauchy–Schwarz supply the two scalar premises with $t=\|d\|$ and $s=\|a\|$. The proof of `eq:trial-linear` expands the full trial value in the specified block coordinates. These coordinate identifications and the block expansion are supplied by the manuscript. The exact polynomial-coordinate checks of the energy drop can be rerun with [the rational verification script](research/check_trial_energy.py).

## Supplemental interval results

The earlier Phase 8 interval work is carried forward in [WindowCertificate.lean](research/WindowCertificate.lean). It proves the widening inequality for a monotone, homogeneous expectation and algebraic certificate and witness facts for the four-reading example. [ThreeAtom.lean](research/ThreeAtom.lean) proves the exact witness moments, positivity of the physical sites and weights, and the exact gap. The supplement also gives the polynomial-majorant and moment-matrix upper-bound arguments. Per-declaration axiom reports for the two modules and an exact moment replay are included. [Window axioms](research/window-axioms.txt) · [Three-atom axioms](research/three-atom-axioms.txt) · [Quadratic-field verification](research/check_interval.py)

## Replaying the current audit

The [named-declaration verifier](verify_lean.py) recompiles the project sources and checks reported axioms. After the default Lake build, the [kernel verifier](verify_kernel.py) enumerates all theorem constants owned by the project modules and collects their transitive axioms. Within the accompanying reproducibility ZIP, `evidence/clean-final-build.log` records the clean project build, `evidence/clean-final-kernel.log` contains the kernel inventory, and `evidence/named-axioms.log` contains the source-level audit. The archive includes 30 project modules with 360 named declarations and 301 compiler-generated theorem constants. The logged axiom union is `propext`, `Classical.choice`, and `Quot.sound`.

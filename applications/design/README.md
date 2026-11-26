# Finite-precision benchmark and measurement choice

The reference is a two-point distribution in one-step survival X with atoms at 1/2−g and 1/2+g and fast amplitude w. The query is the entire window [0.45,0.55]. Its true mass is zero in every example. All competitors may be arbitrary Borel probability distributions on [0,1]. The lower witnesses contain strictly positive survival coordinates and thus use physical finite rates. Time units are multiples of the chosen sampling interval. The half-width is an absolute fraction of the signal. This is a controlled design study with known truth.

**Map.** For each combination of three amplitudes, six separations and five error widths, four interval constraints concern the first four moments. The color shows the certified upper endpoint for window mass. Exact bounds differ by less than 0.00005 in fraction in all 109 benchmark boxes. Markers use a different observable. Every single rate can be excluded, even under adversarial errors of the stated size, when all the intervals for its possible one-step survival have empty intersection after doubling the half-width. Pairwise comparisons use exact rational powers. Thus detecting some heterogeneity and locating it have different measurable thresholds.

**Comparison.** NNLS and first-difference Tikhonov use the same 200-bin uniform survival grid and a weight-100 normalization row, followed by exact floating-point rescaling to sum one. NNLS minimizes squared residuals. Tikhonov uses the largest of 23 predefined penalty weights whose normalized residuals all lie in the error box. The biexponential fit uses two free survival coordinates and a normalized free weight, solved from 18 starts. All methods see the same normalized observations. Benchmarks include 100, 200 and 400 grid bins and reversals of the measurement perturbation. Wall times are descriptive and include each method's tuning or multiple starts. The comparison asks what fraction a point estimate selects and how much the data permit.

**Global certificate.** A finite linear program proposes primal atoms and a dual polynomial. Each primal weight and site is rationalized and, if necessary, mixed with the known feasible reference to repair the original constraints; this repair is specific to the synthetic benchmark. The independent reader verifies nonnegative weights, total mass, and all moment inequalities by fractions. On the three closed subintervals cut by the target boundaries, Bernstein coefficients bound the polynomial minus its required indicator level. Adaptive bisection and an exact intercept correction enforce the inequality on the entire continuum. The checker evaluates the signed error-box support function and compares with the physical witness. These steps protect the result from optimizer tolerances and between-grid violations.

**Commands** (from the project root):

~~~sh
python applications/design/benchmark.py
python applications/design/certificate.py
python applications/design/figure.py
python applications/design/sensitivity.py
~~~

The certificate reader uses the Python standard library. The prospective time comparison holds observed centers at the reference prediction, assumes the same absolute achievable precision for every proposed additional reading and searches the stated finite menu. It evaluates a proposed design conditional on that reference. All exact certificate inputs are in envelopes.json.

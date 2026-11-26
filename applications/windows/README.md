# How much of the light is located near 4.03 ns?

Kaye et al. measured a two-dye solution and separately characterized the two lifetimes, 0.48 and 4.03 ns. The experimental inputs are the archived gate counts in **../optical/gate_counts.csv**. Their source, extraction and shared-reference count calibration are documented in **../optical/README.md**. Draw 1 is fixed at each counting budget. The 300 archived samples at a budget are thinnings of one measured master histogram. [Original study](https://doi.org/10.1371/journal.pone.0169337)

## What the numbers mean

Set Δ = 0.625419675 ns, x = exp(−Δ/τ), τ = −Δ/log x, and physical rate k = 1/τ = −log x/Δ. The map from lifetime to x is increasing. A window (a,b) with a>0 therefore corresponds to exp(−Δ/a)<x<exp(−Δ/b), or 1/b<k<1/a. The fitted measure is normalized first-retained-gate signal, including a possible constant background at x=1. x=0 is the infinitely fast limiting endpoint. For h>4.03 ns the duration window includes every finite τ from 0 up to 4.03+h, with its upper endpoint excluded. The first retained gate spans 3.127098375–3.752518050 ns after excitation. Translation of the equal-width gates preserves exponential moments in the post-response signal under the stated recorded-response assumption.

For the open interval I(h) = {τ: |τ−4.03 ns| < h}, **min** brackets the infimum over every feasible spectrum; **max** brackets the supremum. These two questions use different optimizations. The lower guarantee in the minimum column is one minus an upper bound for signal in the closed complement. The upper endpoint in the minimum column is supplied by a feasible spectrum. For the maximum column these roles are reversed. Exact endpoint comparisons use outward enclosures of exponentials. Polynomial bounds hold on the full continuous survival axis. All individual optimization witnesses are supported at finite, strictly positive lifetimes.

## Counterexample and reference lifetime

The referee's distribution assigns 0.41 to x=0.730 and 0.59 to x=0.902, with lifetimes 1.98728415 and 6.06374901 ns. Every rational moment lies strictly inside its band. The smallest absolute slack is 0.0021192737, in ratio units at gate 4. The least slack as a fraction of the entire corresponding band span is 0.0316571. The window [2,6] ns has zero mass, including its endpoints. The witness also excludes a forced atom at the reference itself. In the other direction, a single lifetime at exactly 4.03 ns satisfies every designated band at both budgets. Hence the exact upper endpoint is one for every centered window of positive half-width. The signal fraction compatible with a broad interval and the fraction guaranteed inside it have distinct scientific interpretations.

## Inverting the resolution curve

The threshold is the **infimum** h for which the lower guarantee reaches the specified fraction. Monotonicity under nesting brackets the threshold without assuming smoothness or attainment at its onset. At each lower endpoint a rational feasible spectrum gives less than the target inside the window. At each upper endpoint the global polynomial certificate guarantees at least the target. The exact rational endpoints are stored in **window_summary.json**.

| Guaranteed signal | Half-width at 12,800 photons (ns) | Half-width at 100,000 photons (ns) |
|---:|---:|---:|
| 10% | [3.328125, 3.34375] | [2.234375, 2.25] |
| 25% | [3.703125, 3.71875] | [2.453125, 2.46875] |
| 50% | [6.8984375, 6.921875] | [3.21875, 3.234375] |
| 75% | No finite threshold | [9.921875, 9.9375] |

At the lower budget, a law with fraction 0.26 at x=1 and 0.74 at x=0.73 satisfies all nine constraints strictly. Every finite window can miss at least 26% of the signal. Continuity in x lets the first atom move arbitrarily close to 1 at a finite rate outside any prespecified finite lifetime window, still inside the bands. This gives the same obstruction for strictly positive finite rates.

For (1.03,7.03) ns, early high-budget gates 1,3,5 permit zero mass. With gate 9 added, the infimum lies between 36.2964% and 36.2966% to outward rounding. Using all nine gates puts the infimum between 45.7424% and 45.7427%. With all nine lower-budget gates the minimum is zero. Gate numbers are relative to the retained reference gate 0. For the separate open interval (1,8) ns, the high-count designated guarantee is 54.49% and the median across 300 thinnings of the ten-certificate-bank lower bound is 42.12% (both zero for the lower budget). Each thinning permits at least one pure-control mixture with outward-checked moments. Coverage for the two designated draws is stated in the manuscript. The median reports within-acquisition counting sensitivity.

## Run and check

From the project root:

~~~sh
python applications/windows/windows.py
python applications/windows/check_windows.py
python applications/windows/reference_panel.py
python applications/windows/window_figure.py
~~~

The first script runs linear programs on a proposal grid and rationalizes the weights and polynomials. The second, independent standard-library checker reads the gate counts and rational certificates. It evaluates all moment constraints, verifies mass normalization, bounds each polynomial in the Bernstein basis on every part of the continuum, checks the original two-atom counterexample and tests all threshold brackets. A common upper bound of 0.001 in fractional amplitude is enforced for each primal–dual gap. The largest observed gap of the 275 archived pairs is 0.000011145 in fractional amplitude, or about 0.001115 percentage points. Twenty half-widths, three gate designs and two budgets give 120 pairs of minimum and maximum enclosures for designated draws. Extra certificates are used in the threshold brackets. The third script verifies the original (1,8) bank and designated duals, reevaluates them over every archived count row, and checks pure-control feasibility by enclosing both endpoint exponentials. The fourth plots directly from the recorded exact interval endpoints. The optional --output-dir / --dir arguments permit independent replay outside the archive. The independent readers use the Python standard library. The proposal solver uses NumPy and SciPy and the figure uses Matplotlib.

The finite-band analysis applies to observed mixed-solution data conditional on the stated signal and counting models. The narrow-window witness and resolution thresholds concern this particular trace, reference gate and calibration. They are empirical conclusions. The accompanying point-resolution asymptotic theorems answer a separate question.

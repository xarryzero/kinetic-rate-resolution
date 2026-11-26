# Controlled tests of finite-precision kinetic resolution

A known reference, an experimentally meaningful tolerance and an independent true maximum make it possible to measure the error of an asymptotic prediction. The objective here is the largest weight at one specified rate. The lifetime-window analysis has a different objective.

## What is measured and what is constructed?

| Class | Input and purpose |
|---|---|
| Measured observations | The optical and NMR application directories contain actual measured traces. The controlled module reads the optical photon counts and repeat-based NMR intervals. |
| Known centers with measured precision | Three prescribed optical populations are evaluated at the full absolute widths of the first designated draw at each photon budget. The reference rates and first-gate weights are stipulated. Nine two-reading tests translate the first two toluene widths to a known single reference. |
| Asymptotic stress tests | The relative widths of the high-photon optical channels are used in two sweeps, one in each theorem. Their overall precision is varied on purpose. The other configurations are mathematical test problems. Within each group the centers are noiseless expectations; the calculations optimize over the entire error box. |

A bulk dye concentration enters the gate weight only after folding in absorption, quantum yield, detection efficiency, response convolution and integration over the reference gate. In the ideal post-response model, multiplying a component amplitude by the integral of its exponential in the reference gate gives its detected gate contribution.

## Search for independently characterized close rates

Kaye et al. supply measured histograms, separate lifetime controls and empirical response information. Their Figure 2 histograms support a localization test on an actual sample. The pure lifetimes differ by nearly an order of magnitude and the two detected fractions in our reference gate are unknown. [Kaye et al., Figure 2](https://doi.org/10.1371/journal.pone.0169337)

Muretta et al. calibrated pure-dye amplitudes and varied binary mixture composition over 0.05 increments. Figure 7 and Table I describe the mixture waveforms and lifetime controls. These calibrations directly address the signal-versus-molar-fraction issue. From the public paper we could verify the figure and calibration procedure. We did not identify raw replicate waveforms and instrument response records for that series in an accessible deposit. [Primary article, Figure 7](https://doi.org/10.1063/1.3480647)

The ATTO643/ATTO655 comparison in *Multi-parameter fluorescence lifetime imaging for high-noise neuroscience applications* uses a 1:1 mixture and pure-dye observations. The authors use concentration as an amplitude prior in the mixture. It gives a useful fitting example. An independent calibration of its first retained gate fractions under our instrument model was not identified. A separate ATTO two-dye study with known concentrations supplies measured photon records on request. Neither series is used as a measured truth for the transition figures. [ATTO643/655, Figure 3](https://pmc.ncbi.nlm.nih.gov/articles/PMC12904526/) · [Binary dye concentration study and data availability](https://pmc.ncbi.nlm.nih.gov/articles/PMC8689154/)

Known signal weights in this module are assigned to the semisynthetic reference. The tests measure a mathematical prediction error at the specified instrument tolerances. They do not establish population coverage for a new measurement or convergence across a physical family of specimens.

## Reproduce

Run from the source root with Python 3 and assertions enabled.

~~~sh
python applications/transition8/benchmark.py
python applications/transition8/nmr_control.py
python applications/transition8/check.py
python applications/transition8/summary.py
python applications/transition8/figure.py
~~~

The first four commands use the standard library. Plotting uses Matplotlib. The archive contains exact fractions for the masses or their certified brackets, the tolerances, the dimensionless predictions and certified discrepancy bounds. The first two commands produce finite-results.json and nmr-control.json. The third command reads the two files and independently verifies every numerical claim using a different linear algebra implementation. Raw gate counts and source NMR bands are read again. The independent checker accepts an alternate finite-results.json path when the accompanying nmr-control.json is in the same directory. Proposal and validation need the two matrix modules named in the benchmark imports as well as the data subsets.

## Geometry and test matrix

The clustered sweep uses one or two reference rates. The two-rate reference has physical displacement indices 0 and 2 times log(1+h) and queries index 1. The baseline survival per unit time is 1/2, or 6/7 for the fluorescence-shaped design. Weights are equal or (h,1−h). The six cases are a baseline four-reading design, a diminishing reference weight, four readings at double cadence, four readings plus time 7 with relative width 128, a one-rate cubic design at times 1 and 3, and four measured-shape photon widths. Every reading enters the finite calculation. The active four readings of the five-channel example can be checked from the recorded design subset. A rational Taylor enclosure for log(1+h) bounds the true physical normalized tolerance at the rationalized test precision. Three values of h and five target tolerances make 90 cases. The figure connects only the tested points.

The separated sweep has four reference atoms in two pairs. The first two centers are separated by h, and the other two by h. Pairs stay a fixed distance apart as h shrinks. The cases vary distance between the pairs, local weight balance, and relative observation widths. Each uses the first eight gates. Five values of h and three normalized tolerances make 60 cases. At each finite parameter the tests establish the alternating raw vertex independently of a small-parameter assumption. The value also has a unique positive physical quadrature. The exact maximum and signed error are available for each configuration.

The optical full-width check uses the high- and low-count intervals, centered on the moments of each synthetic reference as a deliberate calibration translation. For a proposed unit mass at z, the exact minimum multiplier of these half-widths equals the largest absolute moment discrepancy from the reference divided by its channel half-width. The file records the saturation threshold on 2r and on nine measured gates. Weights predicted by a noiseless control give no calibration for a new random sample. The field leading_corner_xi refers to the consecutive 2r-gate design in both entries. The nine-gate maximum uses all nine inequalities.

In the NMR control the true reference survival is 0.60 over the measured 0.505689-second step. Queries are 0.66, 0.69 and 0.72. Each uses the two actual half-widths or one-half or one-quarter of them. Both the physical-rate expansion and survival-coordinate expansion are tested against a rigorously matched physical two-atom law. The relative scale λ=1 uses the actual two half-widths, 0.01744697 and 0.01192912. The control reuses precision only. Its center does not represent the measured toluene trace.

## Why the finite values are global

For a candidate alternating moment corner, normalize the minimum-energy polynomial q to q(z)=1. Its square majorizes the queried point indicator on the real interval. Its coefficient signs certify the selected maximum over the observation box. Subtract the claimed atom from the raw moments. The residual Hankel matrix is flat and positive. Its smaller shifted and complementary blocks are positive definite. Multiplication by X on the residual polynomial space thus has real simple eigenvalues in (0,1). The constant polynomial is a cyclic vector; the spectral weights are positive. This gives an exact physical residual quadrature and equality with the polynomial upper bound. Higher integer-power channels are evaluated by its monic moment recurrence. The independent checker builds determinants and treats the continuous axis algebraically.

For the sparse cubic design the active moments are m1 at its lower band edge and m3 at its upper edge. A residual node b satisfies (m1−z)(b²+zb)+m1 z²=m3. The code encloses b strictly between m1 and 1. The weight at z is (b−m1)/(b−z). The polynomial (X−b)²(X+2b) divided by its value at z is nonnegative on [0,1], vanishes at b, and has only constant, linear and cubic coefficients. Its linear coefficient is negative and its cubic coefficient positive. The certified lower and upper mass differ by less than 10⁻⁴⁸. This is a genuine irregular-time example.

For the NMR control the asserted equality follows directly from a quadratic majorant and an explicit physical two-point distribution. The semisynthetic optical saturation check consists of nine rational inequalities and the global unit-mass upper bound.

## Applicability of a finite prediction

Choose an absolute physical-mass tolerance in advance. Given rigorous bounds L ≤ A ≤ U, a physical prediction ωp has an error of at most max(|L−ωp|, |U−ωp|). The distance of ωp from [L,U] gives an error lower bound. Thus one can accept a prediction when the upper test meets tolerance, reject it when the lower test exceeds tolerance, and refine an inconclusive certificate. For normalized loss divide the enclosure by ω first. On consecutive grids the checked vertex gives the exact value whenever the finite feasibility conditions hold. On a general grid use the physical witness and the original exponential dual enclosure. A large discrepancy rejects an extrapolation of the leading or corrected law. This diagnostic uses each observation box and gives an instance-wise certified error. The theorem's uniform asymptotic remainder and its domain retain their original quantifiers.

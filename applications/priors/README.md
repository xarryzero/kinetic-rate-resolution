# How much does knowledge of the dye lifetimes add?

The six main comparisons use the nine original gate-ratio bands from draw 1 of each archived budget. The target is the fraction of expected counts in the first retained gate coming from lifetimes in the open interval (1,8) ns. A constant background contributes no mass to this event. For fixed control lifetimes the entire event mass equals the long-lived dye amplitude. The control lifetimes were measured in separate dye preparations. In this conditional analysis the nominal values are 0.48 and 4.03 ns. No brightness-to-concentration conversion is assumed. [Physical experiment and pure controls](https://doi.org/10.1371/journal.pone.0169337)

| Allowed sources | 12,800 photons, percent | 100,000 photons, percent |
|---|---:|---:|
| Arbitrary positive distribution and optional constant background | 0 exactly | [54.4935089, 54.4937588] |
| Two fixed lifetimes and optional constant background | [63.80148688,63.80148691] | [85.44715090,85.44715093] |
| Two fixed lifetimes, zero constant background | [83.51320512,83.51320515] | [93.86020265,93.86020268] |
| Each control lifetime within ±1%, optional constant background | [63.47195751,63.47195754] | [85.22276821,85.22276824] |
| Each control lifetime within ±1%, zero constant background | [83.09458704,83.09458707] | [93.27560822,93.27560825] |

Each interval encloses the true minimum for that problem. Display endpoints are outward rounded. The ±1% stress is an assumed range for independently varying lifetimes. It is distinct from the photon-count confidence calibration and has no inferred confidence level. Both laboratory controls continue to lie on the same respective sides of the window boundaries throughout these ranges.

## What constitutes a certificate?

Write p for long signal, b for constant background and 1−p−b for short signal. In survival coordinates a=exp(−Δ/τ_short), d=exp(−Δ/τ_long), the normalized jth reading equals (1−p−b)a^j+p d^j+b. Here Δ=0.625419675 ns. The generator represents the counting bands by the exact rationals used in the original optical audit. Two-variable feasible polygons with outwardly rounded exponentials yield rational weight witnesses. The background fraction is fixed at zero in the background-free rows. A rational polynomial q(x)=Σc_j x^j certifies the converse: q≤0 on short survival sites, q≤1 on long sites, and q(1)≤0 when background is allowed. Then p≥E q≥c₀+Σ min(c_j L_j,c_j U_j). The verifier evaluates this cost from the original nine bands and confirms every primal moment. The largest fixed- or uncertain-lifetime bracket width is three ten-billionths in fractional mass.

For the ±1% calculation, a polynomial is bounded on each *entire* survival interval by rational Bernstein coefficients. This makes its guarantee valid throughout the lifetime rectangle and even for a distribution of lifetimes inside each of the short and long ranges. A feasible two-site signal (and background where allowed) reaches the opposite endpoint of the numerical enclosure. Searching over nine candidate lifetime pairs is used solely to propose this upper witness; the polynomial proves the global lower bound. Open (1,8) membership is unchanged at all relevant uncertainty endpoints.

## Reproduction

Run both commands from the project root with assertions enabled. They require only Python's standard library after the optical inputs have been restored. The reader independently computes the Hoeffding radius, encloses exponential values by an alternating series evaluated after halving the exponent, checks each witness and proves the polynomial upper bounds on the whole allowed supports. It verifies the two unrestricted cases using the existing full-axis optical proof reader. It accepts alternate valid certificate files via --certificates.

~~~sh
python applications/priors/solve_priors.py
python applications/priors/check_priors.py
~~~

The generated file fixed-lifetime-certificates.json contains derived rational endpoints, dual coefficients and primal weights. The primary optical provider retains the original count data. Follow public_release/restore_inputs.py in the public package, then generate the ordinary optical/certificates.json with applications/optical/analyse.py as part of the standard optical replay. The archived designated counterexample and the centered-window analysis are described in applications/windows/README.md.

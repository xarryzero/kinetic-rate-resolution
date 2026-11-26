# What twelve paired tablet profiles say about a static rate distribution

The 12 reference tablets have a common feature. Between 60 and 90 minutes, each releases more material than a static distribution of positive first-order rates permits given its earlier reading. This conclusion survives half a percentage point of rounding at both times. A population-mean analysis with a model-based simultaneous confidence box also excludes every such mixture. The amount of uncertainty one attributes to the assay and the statistical unit determine which conclusion can be drawn.

## Measurements and provenance

Shah, Tsong, Sathe and Liu (1998), *Pharmaceutical Research* 15, 889–896, Table 4, p. 892, Example 2, report four cumulative percentages for each of twelve reference-batch units. We checked all 48 entries in the printed table against the reconstructed table, cert/shah_reference.csv, produced by the [input reader](../../public_release/restore_inputs.py). The totals in percentage points are 419, 714, 951.2 and 1140.9. Times are 30, 60, 90 and 180 minutes. The four readings follow a single unit, and the twelve rows are the replicate units. The zero-time column in the CSV is an imposed origin and is excluded from the statistical calculations. Table 5 summarizes the covariance of these paired readings. [Original paper](https://doi.org/10.1023/A:1011976615750) · [Archival full text, exhibit page 4](https://ptacts.uspto.gov/ptacts/public-informations/petitions/1487755/download-documents?artifactId=5UMrBrVDdrFQlNw-MDv_3WOeWR5P95GB18NVN5lvUoB2Ow0JysUM0UU)

We use the remaining reported fraction, one minus cumulative percentage divided by 100. This fixes the zero-time value at one. The data provide unit trajectories and the reporting precision. They provide no independently calibrated assay bias or kinetic component fractions. Experimental time zero, an ideal instantaneous observation, a correct assay baseline, and an unbiased relation between remaining drug fraction and the proposed signal model are physical assumptions. The analysis concerns the observable and batch used in Table 4. It does not infer a molecular rate distribution, formulation mechanism, or between-batch variation.

## A paired-unit shape check

Let \(u,v\) be a single tablet's true remaining fractions at 60 and 90 min. A static mixture would give \(u=E[X]\), \(v=E[X^{3/2}]\) with \(X=e^{-60K}\). Convexity and its tangent at \(1/4\) imply \(v\ge u^{3/2}\ge 3u/4-1/16\). Every printed row has \(d=3u/4-1/16-v>0\). The smallest displayed contrast is 1.15 percentage points; the sample mean is 3.39167 points. Allowing each reading to move by 0.5 percentage points changes the contrast by at most \(7/8\) of one percentage point. All twelve rows then retain a positive contrast, with the smallest at 0.275 points. An independent shape check using \(v_{90}\ge v_{30}^3\) detects eleven of the twelve.

Define a failure as a reported unit profile whose rounding intervals do not intersect the positive-mixture class. This is a single membership event, even when there are several valid separating inequalities. With iid sampled tablets, the one-sided exact 95% lower confidence limit for the fraction of such reported profiles in the batch is \(0.05^{1/12}=0.77908\). This frequency pertains to reported trajectories with the specified rounding allowance. Unknown time-dependent assay bias or additional measurement noise affects the interpretation as a true physical trajectory. The mixture hypothesis for a population mean is tested separately below.

## Simultaneous inference on the population mean

Treat independent unit vectors as observations of one batch. Under marginally normal unrounded unit measurements with unknown variances, each Student statistic has 11 degrees of freedom. Arbitrary dependence is permitted among the four measurements within a unit. The design fixes four times and familywise level 0.05 before the feasible set or target fractions enter the calculation. The rational critical value 3 gives \(8P(t_{11}>3)<0.05\). The code bounds this tail using the incomplete beta series with an explicit upper remainder. This gives at least 95% joint coverage under the stated model. The intervals concern the population mean of the pre-rounding measurements. Interpreting them as kinetic mean curves additionally requires unbiased observations.

For printed datum \(j,i\), let \(e_{ji}\) be half its displayed unit, converted to remaining-signal fraction. A value printed as 80 permits ±0.5 percentage points; 80.8 permits ±0.05. The mean error is bounded by \(\bar e_i\). The sample-standard-deviation error is bounded by \(\|e_i\|_2/\sqrt{n-1}\), since centering is an orthogonal projection. With \(n=12\), the conservative half-width about the printed mean is
\[
h_i=3s_i/\sqrt{n}+\bar e_i+3\|e_i\|_2/\sqrt{n(n-1)}.
\]
Bounds are rounded outwards at \(10^{-12}\) in the code. Population variances are estimated separately from 12 units; the method uses neither independence across time nor 48 independent readings.

| Minutes | Mean remaining (%) | Between-unit SD (pp) | Simultaneous half-width (pp) |
|---:|---:|---:|---:|
| 30 | 65.0833 | 2.3567 | 2.3552 |
| 60 | 40.5000 | 2.8445 | 2.7776 |
| 90 | 20.7333 | 2.9791 | 3.0437 |
| 180 | 4.9250 | 2.7267 | 2.5864 |

Writing \(L,U\) for the box boundaries, \(L_{30}^3-U_{90}=0.00905345731\). Jensen's inequality \(m_{90}\ge m_{30}^3\) proves global infeasibility. The test of membership controls false rejection at the stated confidence level when the sampling and measurement model hold. To quantify the discrepancy, the smallest common expansion of all four half-widths which recovers feasibility is **0.41670664 percentage points**. The exact value is \(L_{30}-z\) where \(z+z^3=L_{30}+U_{90}\). Every feasible expansion has at least this size by Jensen. At equality the physical single-rate law with 30-minute survival \(z=0.62311429625\) fits the other two bands with strict slack; strict convexity yields uniqueness. An independent 2001-point linear program gives 0.41671045 points, versus the certified continuum result 0.41670664.

The frozen 3.9701199% upper bound at a user-set common half-width of 3.2 percentage points describes a different deterministic question. Its inputs are the observed sample mean and that allowance. The minimum common width about the raw mean is 3.09082654 points. Reported 3.1/3.2/3.3-point sensitivities are retained separately in the archive. No confidence interpretation follows from that choice.

A second calibration assumes independent bounded unit measurements in [0,1] prior to rounding and imposes no normal distribution. This is a different sampling model; the unit range is an assumption on the measurements themselves. Hoeffding's inequality and a union bound give \(8\exp(-24(0.46)^2)<0.05\). Add the column mean rounding allowance to 0.46. These broad simultaneous bands admit both a single rate \(0.016~\mathrm{min}^{-1}\) and a single rate \(0.008~\mathrm{min}^{-1}\). The former places no mass in the target \(K\le0.008\) or \(K\ge0.032\); the latter places all mass in it. Convex mixtures of these two witnesses realize every target mass in [0,1]. This is the exact identified interval for this particular conservative calibration. Other distribution-free procedures can have different power. [Hoeffding (1963)](https://doi.org/10.1080/01621459.1963.10500830)

## Fair fit comparison and a strict continuum certificate

All estimators use these four sample means, a probability normalization and equal squared-error weights. The 121 log-rate bins span 0.001–0.1 per minute; a 61-bin repeat tests mesh sensitivity. The zero-order Tikhonov penalty approximates the integrated squared density on the log-rate axis using \(\lambda\sum w_j^2/\Delta\log k\). Cross-validation holds out a complete tablet and averages held-out prediction error over the four times. Among six fixed penalty choices including zero, both grids select zero. Two-exponential fits use 18 initializations, bounded positive rates and weights summing to one.

| Estimator | RMSE (pp) | Tail signal (%) | Notes |
|---|---:|---:|---|
| Continuum least squares | 2.41336 | 0 | Unique law, certified |
| Two exponentials | 2.41336 | 0 | The two fitted rates coincide to numerical precision |
| Normalized NNLS, 121 bins | 2.41483 | 0 | 2 neighboring populated bins |
| Tikhonov, 121 bins, \(\lambda=0.001\) | 2.70417 | 0 | 24 bins above \(10^{-7}\) |
| Tikhonov, 121 bins, \(\lambda=0.01\) | 3.56546 | 8.63985 | 49 populated bins; regularization sensitivity |

Every listed spectrum misses at least one calibrated constraint. The continuum least-squares solution is mathematically unique even though the calibrated feasible set is empty. To prove this, use powers \(J=\{1,2,3,6\}\), \(X=e^{-30K}\), and sample mean \(y_j\). Choose \(q\) solving \(\sum_{j\in J}(q^j-y_j)j q^{j-1}=0\). A sign bracket inside \((0.62,0.63)\) certifies such a \(q\). The least-squares first variation toward an atom at \(x\) is proportional to
\[
\sum_{j\in J}(q^j-y_j)(x^j-q^j)=(x-q)^2\sum_{i=0}^4 b_i x^i,
\quad
b_i=\sum_{j\in J:j\ge i+2}(q^j-y_j)(j-1-i)q^{j-2-i}.
\]
Each \(b_i\) has a strictly positive rational lower bound in the certificate. The variation is positive off \(q\), including at zero and one, and integration covers arbitrary competing probability measures. Convexity of squared loss makes \(\delta_q\) the unique optimizer. Its rate is \(0.015730526~\mathrm{min}^{-1}\). The 30/90 measurement incompatibility and the global least-squares calculation answer separate experimental questions.

## Reproduction

Run from this directory, with the original project folder structure present.

~~~sh
python tablet_calibration.py
python tablet_fits.py
~~~

The first script uses Python standard-library rational and interval arithmetic for the displayed certificates. The second uses NumPy and SciPy with specified grids and independent fitting algorithms. It checks the least-squares result and repeats the minimum-relaxation problem as a mesh LP. The exact results in calibrated-results.json, numerical fit details in fit-results.json and the frozen four-mean case all derive from the same original reference rows.

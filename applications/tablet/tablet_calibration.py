"""Independent calibration and exact certificates for the 12 published unit profiles."""
import csv
from fractions import Fraction as F
import hashlib
import json
from math import comb
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "cert"))
from check_certificate import I, expminus
from tablet_exact import power, root as sqrt_i

TIMES = (30, 60, 90, 180)
POWERS = (1, 2, 3, 6)


def average(values):
    return sum(values, F(0)) / len(values)


def data():
    source = ROOT / "cert" / "shah_reference.csv"
    with source.open(encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f))
    assert [r["tablet"] for r in rows] == list(map(str, range(1,13)))
    assert all(r["batch"] == "b0" and r["type"] == "Reference" for r in rows)
    strings = [[r[f"t.{t}"] for t in TIMES] for r in rows]
    values = [[1-F(x)/100 for x in row] for row in strings]
    # Infer no hidden decimals in an integer cell: 80 allows ±0.5 percentage point.
    rounding = [[F(1,200*10**(len(s.partition(".")[2]))) for s in row] for row in strings]
    return source, values, rounding


def student_tail():
    # t_11>=3 has probability I_z(11/2,1/2)/2, z=11/20.
    # B(11/2,1/2)=63*pi/256. Bound sqrt(z), pi and the positive series tail.
    z=F(11,20)
    assert F(742,1000)**2 > z
    partial=sum(F(comb(2*k,k),4**k)*z**k/F(11+2*k,2) for k in range(32))
    tail=z**32/(F(75,2)*(1-z))
    upper=F(128,63)*z**5*F(742,1000)*(partial+tail)/F(314,100)
    assert 8*upper < F(1,20)
    return upper


def bisect_increasing(function, lo, hi, steps=110):
    assert function(lo) <= 0 <= function(hi)
    for _ in range(steps):
        mid=(lo+hi)/2
        if function(mid)<=0:
            lo=mid
        else:
            hi=mid
    return I(lo,hi)


def certificate_ls(mean):
    def stat(q):
        return sum((q**j-y)*j*q**(j-1) for j,y in zip(POWERS,mean))
    q=bisect_increasing(stat,F("0.62"),F("0.63"))
    # A sign-changing bracket and continuity give a stationary q in the bracket.
    # Uniqueness follows from strict global support of the variation polynomial.
    coeff=[]
    res=[power(q,j)-I(y) for j,y in zip(POWERS,mean)]
    for i in range(5):
        c=sum((e*I(j-1-i)*power(q,j-2-i) for e,j in zip(res,POWERS) if j>=2+i),I(0))
        assert c.lo>0
        coeff.append(c)
    rmse=sqrt_i(sum((e*e for e in res),I(0))/I(4))
    assert expminus(F(30)*F(".032")).hi<q.lo<q.hi<expminus(F(30)*F(".008")).lo
    return dict(survival30=report(q), quartic_coefficients=[report(c) for c in coeff],
                remaining_residuals=[report(e) for e in res],rmse_fraction=report(rmse),
                optimal_two_tail_mass=0)


def report(x):
    # Outward decimal enclosures stored as integers divided by 10^12.
    s=10**12
    def fmt(a):
        return f"{'-' if a<0 else ''}{abs(a)//s}.{abs(a)%s:012d}"
    return [fmt((s*x.lo).__floor__()),fmt((s*x.hi).__ceil__())]


def main():
    source, rows, digits=data()
    n=len(rows)
    mean=[average(col) for col in zip(*rows)]
    cov=[[sum((row[i]-mean[i])*(row[j]-mean[j]) for row in rows)/(n-1)
          for j in range(4)] for i in range(4)]
    sd=[sqrt_i(I(cov[j][j])) for j in range(4)]
    se=[sqrt_i(I(cov[j][j]/n)) for j in range(4)]
    mean_digits=[average(col) for col in zip(*digits)]
    # |s(latent)-s(displayed)| <= ||r||_2/sqrt(n-1) by contraction of centering.
    margin=[I(3)*s + I(d) + I(3)*sqrt_i(I(sum(v*v for v in col)/(n*(n-1))))
            for s,d,col in zip(se,mean_digits,zip(*digits))]
    # Decimal outward rounding defines the actual calibrated box throughout.
    scale=10**12
    half=[F((h.hi*scale).__ceil__(),scale) for h in margin]
    low=[v-h for v,h in zip(mean,half)]
    high=[v+h for v,h in zip(mean,half)]
    gap=low[0]**3-high[2]
    assert gap>0
    # Smallest additive common relaxation of this certified box: Jensen lower bound,
    # then a single-rate law attaining equality at 30/90 with strict slack at 60/180.
    z=bisect_increasing(lambda x: x**3+x-(low[0]+high[2]),F(0),F(1))
    extra=I(low[0])-z
    assert extra.lo>0
    for j in (1,3):
        reading=power(z,POWERS[j])
        assert reading.lo>low[j]-extra.lo and reading.hi<high[j]+extra.lo
    # Distribution-free sensitivity, independent tablet vectors, unit-range observables.
    # Half-width 0.46 gives 8 exp[-2n*0.46^2]<0.05. No across-time independence.
    beta=F(".46")
    assert (I(8)*expminus(2*n*beta**2)).hi<F(1,20)
    hw=[beta+r for r in mean_digits]
    # The zero-tail 0.016 and unit-tail 0.008 per-minute atoms lie strictly in these bands.
    for rate in map(F,(".016",".008")):
        for t,m,h in zip(TIMES,mean,hw):
            reading=expminus(t*rate)
            assert m-h<reading.lo<=reading.hi<m+h
    pair_gaps=[(v[0]-F(".005"))**3-(v[2]+F(".005")) for v in rows]
    count=sum(g>0 for g in pair_gaps)
    assert count==11
    # Exact one-sided lower bound for the probability of an individual recorded
    # profile violating Jensen robustly at this precision. Solve binomial tail = 0.05.
    lower_prop=bisect_increasing(lambda p: 12*p**11*(1-p)+p**12-F(".05"), F(0),F(1))
    # One shared, rational tangent cuts every tablet even with ±0.5 pp throughout.
    # Y90=E[X^(3/2)], X=exp(-60K), and x^(3/2)>=3x/4-1/16 for all x>=0.
    contrast=[F(3,4)*v[1]-F(1,16)-v[2] for v in rows]
    worst=[v-F(7,4)*F(".005") for v in contrast]
    assert min(worst)==F(11,4000) and len(worst)==12
    all_lower=bisect_increasing(lambda p:p**12-F(".05"), F(0),F(1))
    results=dict(source="Shah et al. 1998, Table 4, reference, p. 892",
                 source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                 unit="fraction remaining, time in minutes", times=list(TIMES),
                 n=n, mean=[str(x) for x in mean],sample_covariance=[[str(x) for x in row] for row in cov],
                 sample_sd=[report(x) for x in sd], bonferroni_multiplier=3,
                 certified_one_sided_t11_tail_upper=float(student_tail()),
                 simultaneous_halfwidths=list(map(str,half)),mean_rounding=list(map(str,mean_digits)),
                 jensen_excess_at_favorable_corners=report(I(gap)),
                 minimum_additional_common_halfwidth=report(extra),
                 unique_survival_at_threshold=report(z),hoeffding_base_halfwidth=str(beta),
                 hoeffding_tail_mass_identified_range=[0,1],paired_violations=count,
                 paired_violation_ids=[i+1 for i,g in enumerate(pair_gaps) if g>0],
                 one_sided_95pct_lower_observed_violation_probability=report(lower_prop),
                 unit_60_to_90=dict(contrast="3/4*m60-1/16-m90",
                     observed=[str(x) for x in contrast], robust_per_unit=[str(x) for x in worst],
                     min_robust_violation=report(I(min(worst))), mean_contrast=report(I(average(contrast))),
                     count=12, one_sided_95pct_lower_prevalence=report(all_lower)),
                 least_squares=certificate_ls(mean))
    (HERE/"calibrated-results.json").write_text(json.dumps(results,indent=2)+"\n",encoding="utf-8")
    print("Simultaneous 95% box: certified infeasible; exact sharp common expansion",report(extra))
    print("Global unique least-squares atom",results["least_squares"]["survival30"])
    print("All reported results independently reproducible from the 48 table entries.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    main()

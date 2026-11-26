"""Generate rigorous inner and outer two-weight LP certificates for fixed dye lifetimes.
A relative-lifetime stress test uses a common outer relaxation and feasible corners.
Run this script from any working directory. It uses only the Python standard library.
"""
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "windows"))
from check_windows import bands, exp_interval, load_counts

DYES = (F("0.48"), F("4.03"))


def constraints(dye_ranges, background, counts, inner):
    """a*p_long + b*p_background >= c, whose coefficients are rational."""
    rows = {"long>=0": (1, 0, 0), "background>=0": (0, 1, 0),
            "short>=0": (-1, -1, -1)}
    if not background:
        rows["background=0"] = (0, -1, 0)
    nodes = [(exp_interval(a)[0], exp_interval(b)[1]) for a,b in dye_ranges]
    lower, upper = bands(counts)
    for j, (lo, hi) in enumerate(zip(lower, upper), 1):
        for side, sign, edge in (("lower", 1, lo), ("upper", -1, hi)):
            # For the lower reading, the optimistic (outer) test uses the largest
            # possible moment. The sufficient inner test uses the smallest.
            end = int((side == "lower") != inner)
            short, long = [x[end]**j for x in nodes]
            rows[f"{j}:{side}"] = (sign*(long-short), sign*(1-short), sign*(edge-short))
    return {n:tuple(map(F,c)) for n,c in rows.items()}


def minimum(rows, want_dual):
    candidates = []
    for (left,(a,b,c)), (right,(d,e,f)) in combinations(rows.items(), 2):
        det = a*e-b*d
        if det == 0:
            continue
        p,q = (c*e-b*f)/det, (a*f-c*d)/det
        if p<0 or q<0 or p+q>1:
            continue
        if any(x*p+y*q<z for x,y,z in rows.values()):
            continue
        if want_dual:
            weights = e/det, -b/det
            if min(weights)<0:
                continue
            candidates.append((p,q,{left:str(weights[0]),right:str(weights[1])}))
        else:
            candidates.append((p,q))
    return min(candidates, key=lambda row: row[:2])


def signed_polynomial_bound(spans, coefficients, background, edges):
    # Certify extrema on the entire allowed dye ranges; each derivative sign
    # is proved before choosing the endpoint that maximizes this polynomial.
    def monomial_bounds(coefs, left, right):
        low = sum(c*(left if c>=0 else right)**j for j,c in enumerate(coefs))
        high = sum(c*(right if c>=0 else left)**j for j,c in enumerate(coefs))
        return low,high

    offsets = []
    for target, (a,b) in enumerate(spans):
        lower, upper = exp_interval(a)[0],exp_interval(b)[1]
        slope = [j*c for j,c in enumerate(coefficients)][1:]
        low,high = monomial_bounds(slope,lower,upper)
        if low>=0:
            max_value = sum(c*upper**j for j,c in enumerate(coefficients))
        elif high<=0:
            max_value = sum(c*lower**j for j,c in enumerate(coefficients))
        else:
            max_value = monomial_bounds(coefficients,lower,upper)[1]
        offsets.append(target-max_value)
    if background:
        offsets.append(-sum(coefficients))
    # Keep rational coefficients compact and preserve the one-sided inequality.
    scale = 10**12
    intercept = F((min(offsets)*scale).__floor__()-1, scale)
    lo,hi=edges
    objective = intercept + sum(c*(l if c>=0 else u) for c,l,u in zip(coefficients[1:],lo,hi))
    return intercept,objective


def solve(n, background, variation, counts):
    spans = [(t*(1-variation),t*(1+variation)) for t in DYES]
    witnesses = []
    for short,long in product(*[sorted({a,b,(a+b)/2}) for a,b in spans]):
        p,q = minimum(constraints([(short,short),(long,long)],background,counts,True),False)
        witnesses.append((p,q,short,long))
    upper,bg,short,long = min(witnesses)
    _,_,dual = minimum(constraints([(short,short),(long,long)],background,counts,False),True)
    coefficients = [F(0)]*10
    for name,weight in dual.items():
        if ":" in name:
            index,side = name.split(":")
            signed = F(weight) if side=="lower" else -F(weight)
            coefficients[int(index)] = signed.limit_denominator(10**8)
    intercept,lower = signed_polynomial_bound(spans, coefficients, background, bands(counts))
    coefficients[0] = intercept
    grid = 10**10
    # One grid unit of slack allows independent, tighter exponential enclosures.
    out_lo = F((lower*grid).__floor__()-1,grid)
    out_hi = F((upper*grid).__ceil__()+1,grid)
    return dict(photons=n, draw=1, background=background, relative_range=str(variation),
                long_fraction=[str(out_lo),str(out_hi)], minorant=[str(x) for x in coefficients],
                witness=dict(short_ns=str(short),long_ns=str(long),
                             long_weight=str(upper),background_weight=str(bg)))


if __name__ == "__main__":
    counts = load_counts()
    result = [solve(n,b,v,counts[n,1]) for v in (F(0),F("0.01"))
              for n in (12800,100000) for b in (True,False)]
    for row in result:
        limits = [float(F(v))*100 for v in row["long_fraction"]]
        print(row["photons"],row["background"],row["relative_range"],limits)
    (HERE/"fixed-lifetime-certificates.json").write_text(json.dumps(result,indent=2)+"\n",
                                                         encoding="utf8")

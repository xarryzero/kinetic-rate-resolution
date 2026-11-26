"""Independent exact checker for fixed and uncertain dye lifetimes.
Reconstructs designated rational counting bands; checks full-support polynomial
minorants, primal weights, all nine true moments, and the unrestricted row.
"""
import argparse
import csv
from fractions import Fraction as F
import hashlib
import json
from math import comb, factorial, isqrt
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
OPTICAL = HERE.parent/"optical"
SITES = F("0.48"), F("4.03")
STEP = F("0.625419675")
BUDGETS = (12800,100000)
SOURCE_SHA = "1a26aa6033cb400f554097e8ad70700072c0d9bbe514ef94092dc4731904a98b"


def source_data():
    path=OPTICAL/"gate_counts.csv"
    assert hashlib.sha256(path.read_bytes()).hexdigest()==SOURCE_SHA
    result={}
    with path.open(newline="",encoding="utf8") as stream:
        for row in csv.DictReader(stream):
            if int(row["draw"])==1 and int(row["sample_photons"]) in BUDGETS:
                result[int(row["sample_photons"])]=[int(row[f"gate_{j}"]) for j in range(10)]
    assert set(result)==set(BUDGETS)
    return result


def intervals(counts):
    lines=[]
    for c in counts[1:]:
        n=c+counts[0]
        g=10**9
        k=isqrt(7*g*g//(2*n))
        assert 2*n*k*k<=7*g*g<2*n*(k+1)**2
        rad=F(k+1,g)
        a=max(F(0),F(c,n)-rad)
        b=min(F(1),F(c,n)+rad)
        lines.append((a/(1-a),min(F(1),b/(1-b)) if b<1 else F(1)))
    return lines


def survival(tau):
    # Evaluate exp(-STEP/tau) as the square of an alternating enclosure. The
    # short dye gives the largest exponent and still has STEP/(2*tau)<1.
    t=STEP/(2*tau)
    assert 0<t<1
    upper=sum(((-t)**j/F(factorial(j)) for j in range(31)),F(0))
    lower=upper-t**31/F(factorial(31))
    assert lower>0
    scale=10**19
    return F((lower**2*scale).__floor__(),scale),F((upper**2*scale).__ceil__(),scale)


def positive_on_segment(coefs, left, right):
    """Sufficient Bernstein coefficient test on the whole closed interval."""
    n=len(coefs)-1
    monomials=[sum(coefs[i]*comb(i,j)*left**(i-j) for i in range(j,n+1))*(right-left)**j
               for j in range(n+1)]
    bernstein=[sum(monomials[j]*F(comb(i,j),comb(n,j)) for j in range(i+1)) for i in range(n+1)]
    assert min(bernstein)>=0


def check_row(row, data):
    budget=row["photons"]
    assert row["draw"]==1 and type(row["background"]) is bool
    span=F(row["relative_range"])
    assert span in (0,F(1,100))
    sites=[(t*(1-span),t*(1+span)) for t in SITES]
    poly=list(map(F,row["minorant"]))
    assert len(poly)==10
    for indicator,(tmin,tmax) in enumerate(sites):
        positive_on_segment([indicator-poly[0],*[-c for c in poly[1:]]],
                            survival(tmin)[0],survival(tmax)[1])
    if row["background"]:
        assert sum(poly)<=0
    edges=intervals(data[budget])
    guaranteed=poly[0]+sum(c*(lo if c>=0 else hi) for c,(lo,hi) in zip(poly[1:],edges))
    witness=row["witness"]
    taus=list(map(F,[witness["short_ns"],witness["long_ns"]]))
    assert all(a<=t<=b for t,(a,b) in zip(taus,sites))
    (al,au),(bl,bu)=map(survival,taus)
    p,q=F(witness["long_weight"]),F(witness["background_weight"])
    s=1-p-q
    assert min(p,q,s)>=0 and (row["background"] or q==0)
    for j,(lo,hi) in enumerate(edges,1):
        assert lo<=s*al**j+p*bl**j+q<=s*au**j+p*bu**j+q<=hi
    a,b=map(F,row["long_fraction"])
    assert 0<=a<=guaranteed<=p<=b<=1 and b-a<F(4,10**10)
    reported={(12800,True):"63.8015",(100000,True):"85.4472",
              (12800,False):"83.5132",(100000,False):"93.8602"}
    if span==0:
        target=F(reported[budget,row["background"]])
        assert target-F(1,20000)<100*a<=100*b<target+F(1,20000)


def unrestricted(data):
    # Each archived polynomial is checked on the continuum by the original
    # independent Bernstein reader, including exact feasibility of its witness.
    sys.path.insert(0,str(OPTICAL))
    from certify import verify
    records=json.loads((OPTICAL/"certificates.json").read_text(encoding="utf8"))
    for budget in BUDGETS:
        rows=[c for c in records if c["photons"]==budget and c["target"]=="outside"]
        assert len(rows)==1
        cert=rows[0]
        assert cert["rows"] is None and F(cert.get("bias",0))==0
        verify(cert,data[budget])
        L=max(F(0),1-F(cert["dual"])); U=1-F(cert["primal"])
        if budget==12800: assert L==U==0
        else: assert F("54.485")<100*L<=100*U<F("54.495")
        print("Unrestricted",budget,f"[{float(L)*100:.8f}, {float(U)*100:.8f}] %")


def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificates",type=Path,default=HERE/"fixed-lifetime-certificates.json")
    args=parser.parse_args()
    data=source_data()
    unrestricted(data)
    rows=json.loads(args.certificates.read_text(encoding="utf8"))
    expected={(n,b,v) for n in BUDGETS for b in (False,True) for v in (F(0),F(1,100))}
    assert len(rows)==len(expected) and {(r['photons'],r['background'],F(r['relative_range'])) for r in rows}==expected
    for row in rows:
        check_row(row,data)
    print("PASS. Two unrestricted checks, four fixed-lifetime and four full-interval sensitivity certificates.")

if __name__=="__main__":
    main()

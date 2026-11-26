"""Exact certificate checker for a consecutive-time experiment. Standard library only."""
from fractions import Fraction as F
from math import comb
import json
from pathlib import Path

ZERO, ONE = F(0), F(1)
LEFT, RIGHT = F(9, 20), F(11, 20)


def bernstein(poly, left, right):
    degree = len(poly) - 1
    power = [sum(poly[j] * comb(j, i) * left ** (j-i) * (right-left) ** i
                 for j in range(i, degree+1)) for i in range(degree+1)]
    return [sum(power[i] * F(comb(k, i), comb(degree, i)) for i in range(k+1))
            for k in range(degree+1)]


def verified_minimum(coefficients, depth=0):
    """A rigorous lower bound on a polynomial over the entire closed cell."""
    least = min(coefficients)
    if least >= 0 or min(coefficients[0], coefficients[-1])-least < F(1,10**8) or depth == 16:
        return least
    left, right = [], []
    row = coefficients
    while row:
        left.append(row[0]); right.append(row[-1])
        row = [(a+b)/2 for a,b in zip(row,row[1:])]
    return min(verified_minimum(left,depth+1), verified_minimum(right[::-1],depth+1))


def correction(poly):
    lower = ZERO
    for a,b,target in [(ZERO,LEFT,0),(LEFT,RIGHT,1),(RIGHT,ONE,0)]:
        local = list(poly); local[0] -= target
        lower = min(lower, verified_minimum(bernstein(local,a,b)))
    return -lower


def check(case):
    times = case['times']; center = list(map(F,case['readings'])); eta=F(case['eta'])
    assert len(times)==len(center)>0 and len(set(times))==len(times) and min(times)>0 and eta>=0
    atoms = [(F(x),F(p)) for x,p in case['witness']]
    assert sum(p for x,p in atoms)==1 and all(0<x<=1 and p>=0 for x,p in atoms)
    assert all(abs(sum(p*x**t for x,p in atoms)-y)<=eta for t,y in zip(times,center))
    low=sum((p for x,p in atoms if LEFT<=x<=RIGHT),ZERO)
    poly=list(map(F,case['majorant']))
    assert len(poly)==max(times)+1 and all((j in times or u==0) for j,u in enumerate(poly) if j)
    shift=correction(poly)
    upper=min(ONE,poly[0]+shift+sum(poly[t]*y+abs(poly[t])*eta for t,y in zip(times,center)))
    assert low==F(case['lower']) and upper==F(case['upper']) and low<=upper
    return float(low),float(upper)


if __name__=='__main__':
    cases=json.loads(Path(__file__).with_name('envelopes.json').read_text())['cases']
    validated=[check(case) for case in cases]
    print(f'{len(validated)} continuous-space enclosures verified. Widest gap {max(b-a for a,b in validated):.5g}.')

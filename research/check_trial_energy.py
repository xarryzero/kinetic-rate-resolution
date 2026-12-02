"""Exact check of the trial-energy identity in polynomial coordinates.

The constraint basis X^j - z^j for j=1,...,r spans the directions of zero
evaluation. Its Gram matrix need not come from an orthonormal basis.
"""
from fractions import Fraction as F
from math import prod
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "matrix"))
from check_multicenter import ldlt, poly_mul
from verify_candidate import val


def nodal(nodes):
    p = [F(1)]
    for a in nodes:
        p = poly_mul(p, [-a, F(1)])
    return p


def evaluate(nodes, weights, z, xi):
    r = len(nodes)
    p = nodal(nodes)
    cards = []
    for a in nodes:
        others = nodal([b for b in nodes if b != a])
        cards.append([c / val(others, a) for c in others])
    ell = [val(card, z) for card in cards]
    s = sum(t*t/w for t, w in zip(ell, weights))
    d2 = val(p,z)**2 / s
    sigma = [0] + [F(j % 2 + 1) for j in range(1,2*r+1)]
    price = sum(w*abs(t) for w,t in zip(sigma,poly_mul(p,p)))
    eta = xi*d2/price
    moments = [sum(w*a**j for a,w in zip(nodes,weights)) + (-1)**j*eta*sigma[j]
               for j in range(2*r+1)]

    def energy(a,b):
        return sum(x*y*moments[i+j] for i,x in enumerate(a) for j,y in enumerate(b))

    f = xi/(1+xi)
    trial = [(1-f)*c/val(p,z) for c in p]
    for card,t,w in zip(cards,ell,weights):
        for i,c in enumerate(card):
            trial[i] += f*t*c/(s*w)
    assert val(trial,z)==1
    tangents = [[-z**j] + [F(i==j) for i in range(1,r+1)] for j in range(1,r+1)]
    a = [energy(trial,h) for h in tangents]
    t = [[energy(h,k) for k in tangents] for h in tangents]
    solved = ldlt(t,a)
    drop = sum(x*y for x,y in zip(a,solved))
    energy0 = energy(trial,trial)
    gram = [[moments[i+j] for j in range(r+1)] for i in range(r+1)]
    kernel = ldlt(gram, [z**j for j in range(r+1)])
    minimum = 1/val(kernel,z)
    assert drop >= 0 and minimum == energy0-drop
    return {"r": r, "xi": str(xi), "vertices": list(map(str,nodes)),
            "normalized_drop":str(s*drop),"normalized_minimum":str(s*minimum),
            "normalized_trial":str(s*energy0)}


def main():
    rows = []
    for r in [1,2,4]:
        for h in map(lambda n:F(1,n), [16,64,256]):
            nodes = [F(1,4),F(1,4)+h,F(3,4),F(3,4)+h][:r]
            weights = [F(i+1,r*(r+1)//2) for i in range(r)]
            for xi in [F(1,4),F(1),F(4)]:
                rows.append(evaluate(nodes,weights,nodes[0]+h/2,xi))
    print(json.dumps(rows,indent=2))

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use normal Python with assertions enabled")
    main()

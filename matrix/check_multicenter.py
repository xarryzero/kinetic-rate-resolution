"""Exact finite-radius audit for two separated pairs on the first eight powers."""
from fractions import Fraction as F
from math import prod
from pathlib import Path
import json

from verify_candidate import derivative, gcd, open_roots, val


def poly_mul(a, b):
    c = [F(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            c[i + j] += ai * bj
    return c


def ldlt(matrix, rhs=None):
    """Exact positive definiteness and, optionally, a symmetric linear solve."""
    size = len(matrix)
    L = [[F(i == j) for j in range(size)] for i in range(size)]
    D = []
    for k in range(size):
        D.append(matrix[k][k] - sum(L[k][i]**2 * D[i] for i in range(k)))
        assert D[k] > 0
        for j in range(k+1, size):
            L[j][k] = (matrix[j][k] - sum(L[j][i] * L[k][i] * D[i]
                                            for i in range(k))) / D[k]
    if rhs is None:
        return
    y = []
    for i in range(size):
        y.append(rhs[i] - sum(L[i][j]*y[j] for j in range(i)))
    x = [F(0)] * size
    for i in reversed(range(size)):
        x[i] = y[i]/D[i] - sum(L[j][i]*x[j] for j in range(i+1,size))
    return x


def run(h):
    x = [F(1,4), F(1,4)+h, F(3,4), F(3,4)+h]
    w = [F(j,10) for j in (1,2,3,4)]
    z = F(1,4) + h/2
    pp = [prod(a-b for b in x if a != b) for a in x]
    D = prod(z-a for a in x)
    ell = [D / ((z-a)*b) for a, b in zip(x, pp)]
    S = sum(t*t/u for t,u in zip(ell,w))
    d2 = D*D/S
    eps2 = max(d2/(u*b*b) for u,b in zip(w,pp))
    eta = d2 / 16
    sig = [0,1,2,1,2,1,2,1,2]
    m = [sum(u*a**j for a,u in zip(x,w)) + (-1)**j*eta*sig[j]
         for j in range(9)]
    H = [[m[i+j] for j in range(5)] for i in range(5)]
    q = ldlt(H, [z**i for i in range(5)])
    A = 1 / val(q,z)
    norm = val(q,z)
    q = [p/norm for p in q]
    square = poly_mul(q,q)
    assert all(c * (-1)**j > 0 for j,c in enumerate(square))
    assert len(gcd(q, derivative(q))) == 1 and open_roots(q,F(0),F(1)) == 4
    assert val(q,z) == 1 and sum(c*m[j] for j,c in enumerate(square)) == A
    # Independent feasibility/exactness by the other Hausdorff block and a
    # null-vector test. Its upper-left 4x4 PD minor plus its kernel give PSD.
    rem = [v-A*z**j for j,v in enumerate(m)]
    ldlt([[rem[i+j] for j in range(4)] for i in range(4)])
    assert q[4] and all(sum(q[j]*rem[i+j] for j in range(5))==0 for i in range(5))
    ldlt([[rem[i+j+1]-rem[i+j+2] for j in range(4)] for i in range(4)])
    P = [F(1)]
    for xi in x:
        P = poly_mul(P,[-xi,F(1)])
    C = sum(sig[j]*abs(t) for j,t in enumerate(poly_mul(P,P)))
    theory = C/(16+C)
    C_i = []
    for a in x:
        R = [F(1)]
        for b in x:
            if a != b:
                R = poly_mul(R,[-b,F(1)])
        C_i.append(sum(sig[j]*abs(t) for j,t in enumerate(poly_mul(R,P))))
    pi = [d2 / (v*(z-a)**2*b**2) for a,b,v in zip(x,pp,w)]
    assert sum(pi)==1
    alpha = C/16
    bias = sum(t*(z-a)*c for t,a,c in zip(pi,x,C_i))
    corrected = theory - (2*alpha/F(16)/(1+alpha)**2)*bias
    return {"h":str(h),"epsilon_squared":str(eps2),"eta":str(eta),"C":str(C),
            "S":str(S),"mass":str(A),"normalized_mass":str(S*A),
            "transition":str(theory),"absolute_gap":str(abs(S*A-theory)),
            "corrected_transition":str(corrected),"corrected_gap":str(abs(S*A-corrected)),
            "simple_roots_inside_unit_interval":4,
            "residual_hankel_rank":4,"residual_localizer_positive_definite":True}


if __name__=="__main__":
    rows=[run(F(1,i)) for i in (16,32,64,128)]
    Path(__file__).with_name("multicenter_results.json").write_text(
        json.dumps(rows,indent=2)+"\n",encoding="utf-8")
    for row in rows:
        print(row["h"], *[f"{float(F(row[k])):.9f}" for k in
                          ("mass","normalized_mass","transition","corrected_transition","corrected_gap")])

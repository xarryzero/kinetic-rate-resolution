"""Exact finite original-band mass at a nested point and an independent low-rank kernel."""
from fractions import Fraction as F
from itertools import combinations
from math import factorial, prod
from pathlib import Path
import json

def solve(A, b):
    a=[list(row)+[rhs] for row,rhs in zip(A,b)]
    n=len(a)
    for j in range(n):
        i=next(i for i in range(j,n) if a[i][j])
        a[i],a[j]=a[j],a[i]
        a[j]=[v/a[j][j] for v in a[j]]
        for i in range(n):
            if i!=j:
                d=a[i][j]
                a[i]=[v-d*w for v,w in zip(a[i],a[j])]
    return [a[i][-1] for i in range(n)]

def positive_definite(matrix):
    A=[row[:] for row in matrix]
    while A:
        d=A[0][0]
        if d<=0:return False
        A=[[A[i][j]-A[i][0]*A[0][j]/d for j in range(1,len(A))]
           for i in range(1,len(A))]
    return True

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def lagrange(nodes,x):
    return [prod((x-y)/(v-y) for y in nodes if y!=v) for v in nodes]

def kernel_mass(nodes,weights,z,eta):
    # The raw alternating moment box vertex equals the reference plus
    # eta delta_{-1} minus eta delta_0, exactly even before taking limits.
    augmented=[*nodes,F(-1)]
    a,b=lagrange(augmented,z),lagrange(augmented,F(0))
    W=[*weights,eta]
    def K(x,y):
        return sum(v*w/m for v,w,m in zip(x,y,W))
    denominator=1-eta*K(b,b)
    assert denominator>0
    return 1/(K(a,a)+eta*K(a,b)**2/denominator)

def sample(h):
    u=F(1,2)
    nodes=[u,u/(1+h*h)**2,u/(1+h)]
    z=u/(1+h*h)
    weights=[F(1,3)]*3
    eta=h**10/728
    original=[sum(w*x**j for x,w in zip(nodes,weights)) for j in range(7)]
    m=[x+(-1)**j*eta if j else x for j,x in enumerate(original)]
    A=[[m[i+j] for j in range(4)] for i in range(4)]
    assert positive_definite(A)
    v=[z**i for i in range(4)]
    co=solve(A,v)
    mass=1/dot(v,co)
    assert mass==kernel_mass(nodes,weights,z,eta)
    q=[c*mass for c in co]   # q(z)=1, q^2 is the raw-band certificate
    sq=[sum(q[i]*q[j-i] for i in range(4) if 0<=j-i<4) for j in range(7)]
    assert all((-1)**j*sq[j]>0 for j in range(1,7))
    assert dot(m,sq)==mass
    residual=[m[j]-mass*z**j for j in range(7)]
    A0=[[residual[i+j] for j in range(3)] for i in range(3)]
    assert positive_definite(A0)
    assert all(sum(q[j]*residual[i+j] for j in range(4))==0 for i in range(4))
    # Interval localizer is strictly positive, hence all r residual
    # quadrature nodes are physical and interior, and their weights positive.
    assert positive_definite([[residual[i+j+1]-residual[i+j+2] for j in range(3)] for i in range(3)])
    return dict(h=str(h),eta=str(eta),mass=float(mass),
                exact_numerator=str(mass.numerator),exact_denominator=str(mass.denominator),
                error_over_h=float((mass-F(2,5))/h))

if __name__=="__main__":
    for d,expected in [(2,4),(6,728)]:
        assert min(factorial(d)*sum(F(2**j,abs(prod(j-v for v in [0,*J] if v!=j)))
                    for j in J) for J in combinations(range(1,7),d))==expected
    rows=[sample(F(1,n)) for n in [8,16,32,64,128,256,512,1024,2048]]
    print([(r["h"],r["mass"]) for r in rows])
    Path(__file__).with_name("nested_results.json").write_text(json.dumps(rows,indent=2)+"\n")

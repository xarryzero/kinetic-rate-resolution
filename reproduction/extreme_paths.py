"""Exact-rational tests for interior-node and signed finite-error formulas.
Run with CPython 3.11+ from any directory. No third-party packages.
Prints JSON including exact sign and Sturm counts and compact diagnostics.
"""
from fractions import Fraction as F
from math import prod
import json

def mul(p,q):
    a=[F(0)]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            a[i+j]+=x*y
    return a
def poly(roots):
    p=[F(1)]
    for x in roots:
        p=mul(p,[-x,1])
    return p
def evaluate(p,x):return sum(c*x**i for i,c in enumerate(p))
def solve(mat,b):
    a=[row[:]+[y] for row,y in zip(mat,b)]
    for i in range(len(a)):
        k=next(k for k in range(i,len(a)) if a[k][i])
        a[i],a[k]=a[k],a[i]
        a[i]=[v/a[i][i] for v in a[i]]
        for k in range(len(a)):
            if k!=i:
                factor=a[k][i]
                a[k]=[u-factor*v for u,v in zip(a[k],a[i])]
    return [row[-1] for row in a]
def sturm_positive_unit_roots(p):
    chain=[p,[i*c for i,c in enumerate(p) if i]]
    while chain[-1]:
        rem=chain[-2][:]
        div=chain[-1]
        while rem and len(rem)>=len(div):
            n=len(rem)-len(div)
            factor=rem[-1]/div[-1]
            for i,x in enumerate(div):
                rem[i+n]-=factor*x
            while rem and not rem[-1]: rem.pop()
        if not rem:break
        chain.append([-x for x in rem])
    def variations(t):
        vals=[evaluate(q,t) for q in chain]
        signs=[v>0 for v in vals if v]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    assert p[0] and evaluate(p,F(1)) and len(chain[-1])==1
    return variations(0)-variations(1)
def case(label,x,w,z,width,xi,h):
    r=len(x); n=2*r; P=poly(x)
    R=[poly(x[:i]+x[i+1:]) for i in range(r)]
    lp=[evaluate(R[i],z)/evaluate(R[i],a) for i,a in enumerate(x)]
    omega=1/sum(l*l/v for l,v in zip(lp,w)); d2=omega*evaluate(P,z)**2
    coeff_cost=lambda p:sum(s*abs(a) for s,a in zip(width,p[1:]))
    C=coeff_cost(mul(P,P)); eta=d2*xi/C
    pi=[omega*l*l/v for l,v in zip(lp,w)]
    eps2=max((z-a)**2*p for a,p in zip(x,pi))
    ref=[sum(v*a**j for a,v in zip(x,w)) for j in range(n+1)]
    m=[ref[0]]+[ref[j]+(-1)**j*eta*width[j-1] for j in range(1,n+1)]
    G=[[m[i+j] for j in range(r+1)] for i in range(r+1)]
    # Positive pivots give Sylvester's criterion without floating-point conversion.
    H=[row[:] for row in G]
    for i in range(r+1):
        assert H[i][i]>0
        for k in range(i+1,r+1):
            factor=H[k][i]/H[i][i]
            for j in range(i,r+1):H[k][j]-=factor*H[i][j]
    v=solve(G,[z**i for i in range(r+1)])
    mass=1/evaluate(v,z); q=[a*mass for a in v]
    assert evaluate(q,z)==1 and len(q)==r+1 and q[-1]
    assert sturm_positive_unit_roots(q)==r
    sq=mul(q,q)
    assert all(c*(-1)**i>0 for i,c in enumerate(sq))
    assert sum(a*b for a,b in zip(sq,m))==mass
    # The resulting (r+1)-node quadrature is positive by cardinal-square exactness.
    f=xi/(1+xi)
    linear=-2*f*f*sum(p*(z-a)*coeff_cost(mul(ri,P))/C for p,a,ri in zip(pi,x,R))
    rem=mass/omega-f-linear
    return dict(path=label,r=r,h=str(h),xi=str(xi),omega=float(omega),mass_normalized=float(mass/omega),
                signed_remainder_over_epsilon_squared=float(rem/eps2),interior_residual_roots=r)
def main():
    rows=[]
    for k in (4,8,12,16):
        h=F(1,2**k); a=F(1,3); b=F(2,3)
        for xi in (F(1,3),F(1),F(3)):
            for label,x,w,z,width in [
                ('one-sided, exact first row',[a],[F(1)],a+h,[0,1]),
                ('three nested nodes, vanishing weights',[a,a+h**3,a+h],[h**4,h,1-h-h**4],a+h**2,[0,1,2,0,1,3]),
                ('two separated pairs, fading weight',[a,a+h**2,b,b+h],[h**2,F(1,4),F(1,4),F(1,2)-h**2],a+h**2/2,[1,2,0,1,0,2,0,1])]:
                rows.append(case(label,x,w,z,width,xi,h))
    print(json.dumps(rows,indent=2))
if __name__=='__main__':main()

"""Certify finite physical point-mass maxima on known reference distributions.

Every fraction driving a bound is rational. Time units in the cluster sweep
are a fixed reference interval; the empirical benchmark uses the optical gate.
"""
from fractions import Fraction as F
from itertools import combinations
from math import factorial, prod, isqrt
from pathlib import Path
import csv
import json
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0,str(ROOT/'matrix'))
from check_multicenter import ldlt, poly_mul
from verify_candidate import val, open_roots, derivative, gcd
sys.path.insert(0,str(ROOT/'applications'/'optical'))
from certify import bands, load_counts, STEP

def poly(nodes):
    out = [F(1)]
    for site in nodes:
        out = poly_mul(out, [-site,F(1)])
    return out

def geometry(x,w,z):
    d = prod(z-a for a in x)
    pp = [prod(a-b for b in x if a!=b) for a in x]
    ell = [d/((z-a)*v) for a,v in zip(x,pp)]
    omega = 1/sum(e*e/u for e,u in zip(ell,w))
    d2 = d*d*omega
    pi = [omega*e*e/u for e,u in zip(ell,w)]
    return omega,d2,pi

def design(times,sigma,r,kbase):
    def subcost(sub):
        return factorial(2*r)*sum(sigma[j]/(kbase**j*abs(prod(j-i for i in (0,*sub) if i!=j))) for j in sub)
    return min((subcost(sub),sub) for sub in combinations(times,2*r))

def log_bounds(h):
    assert 0<h<=F(1,4)
    n=26
    lower=sum((-1)**(k-1)*h**k/k for k in range(1,n+1))
    return lower,lower+h**(n+1)/(n+1)

def sq_bounds(x):
    assert x>=0
    k=10**64
    v=isqrt(x.numerator*k*k//x.denominator)
    return F(v,k),F(v+1,k)

def moment(x,w,j):
    return sum(a**j*u for a,u in zip(x,w))

def solve_grid(x,w,z,widths):
    """Check a feasible quadrature at the alternating vertex and a global dual."""
    r=len(x)
    m=[F(1)]+[moment(x,w,j)+(-1)**j*widths[j] for j in range(1,2*r+1)]
    G=[[m[i+j] for i in range(r+1)] for j in range(r+1)]
    q=ldlt(G,[z**j for j in range(r+1)])
    mass=1/val(q,z)
    q=[mass*v for v in q]
    assert 0<mass<1 and val(q,z)==1
    dual=poly_mul(q,q)
    assert all(c*(-1)**j>0 for j,c in enumerate(dual))
    assert len(gcd(q,derivative(q)))==1 and open_roots(q,F(0),F(1))==r
    rem=[y-mass*z**j for j,y in enumerate(m)]
    ldlt([[rem[i+j] for i in range(r)] for j in range(r)])
    ldlt([[rem[i+j+1]-rem[i+j+2] for i in range(r)] for j in range(r)])
    assert all(sum(q[j]*rem[i+j] for j in range(r+1))==0 for i in range(r+1))
    assert sum(c*y for c,y in zip(dual,m))==mass
    for n in range(2*r+1,max(widths)+1):
        rem.append(-sum(q[j]*rem[n-r+j] for j in range(r))/q[r])
        if n in widths:
            assert abs(rem[n]+mass*z**n-moment(x,w,n))<=widths[n]
    return mass,q

def sparse_cubic(x,z,widths):
    """Two readings at times 1,3: a cubic dual with a single double root b."""
    m1=x-widths[1]
    m3=x**3+widths[3]
    rad=z*z+4*(m3-m1*z*z)/(m1-z)
    slo,shi=sq_bounds(rad)
    blo,bhi=(slo-z)/2,(shi-z)/2
    assert 0<z<m1<blo<=bhi<1
    def eq(b):return (m1-z)*(b*b+z*b)+m1*z*z-m3
    assert eq(blo)<=0<=eq(bhi)
    # The weight function is increasing in b. The exact in-between b makes
    # the population at z,b fit m1,m3. Its cubic dual is written in README.
    return ((blo-m1)/(blo-z),(bhi-m1)/(bhi-z))

def cluster_sweep():
    out=[]
    for form in ('balanced','weak','wide cadence','extra gate','sparse cubic','photon-shaped'):
        for h in map(lambda j:F(1,j),(8,32,128)):
            for target in (F(1,4),F(1,2),F(1),F(2),F(4)):
                r=1 if form=='sparse cubic' else 2
                jx=[0] if r==1 else [0,2]
                wz=[F(1)] if r==1 else ([h,1-h] if form=='weak' else [F(1,2)]*2)
                omega,d0,_=geometry(jx,wz,F(1))
                kbase=F(6,7) if form=='photon-shaped' else F(1,2)
                step=2 if form=='wide cadence' else 1
                sig=({1:F(1),3:F(1)} if r==1 else {step*j:F(1) for j in range(1,2*r+1)})
                if form=='extra gate': sig[7]=F(128)
                if form=='photon-shaped': sig={i+1:s for i,s in enumerate(optical_shape()[:4])}
                cost,sub=design(list(sig),sig,r,kbase)
                L,U=log_bounds(h)
                eta=F(format(float(target*d0*((L+U)/2)**(2*r)/cost),'.15g'))
                xi=(eta*cost/(U**(2*r)*d0),eta*cost/(L**(2*r)*d0))
                anchor=(kbase/(1+h))**step
                nodes=[(kbase/(1+h)**j)**step for j in jx]
                widths={j//step:eta*s for j,s in sig.items()}
                if r==1:
                    alo,ahi=sparse_cubic(nodes[0],anchor,widths)
                else:
                    alo,_=solve_grid(nodes,wz,anchor,widths)
                    ahi=alo
                fl,fu=(u/(1+u) for u in xi)
                err=max(abs(alo/omega-fu),abs(ahi/omega-fl))
                out.append(dict(design=form,h=h,target=target,n=len(sig),eta=eta,omega=omega,
                                xilo=xi[0],xihi=xi[1],alo=alo,ahi=ahi,err=err,
                                active_design='/'.join(map(str,sub))))
    return out

def separated_sweep():
    out=[]
    for scenario in ('asymmetric','reversed local weight','shifted far pair','photon-shaped'):
        for denominator in (16,32,64,128,256):
            h=F(1,denominator)
            near=F(1,4);far=F(3,4) if scenario!='shifted far pair' else F(9,16)
            if scenario=='photon-shaped': near,far=F(17,20),F(43,100)
            nodes=[near,near+h,far,far+h]
            z=near+h/2
            weights=[F(j,10) for j in ((2,1,3,4) if scenario=='reversed local weight' else (1,2,3,4))]
            for xi in (F(1,4),F(1),F(4)):
                sigma=[0,1,2,1,2,1,2,1,2]
                if scenario=='photon-shaped': sigma=[0,*optical_shape()[:8]]
                omega,d2,pi=geometry(nodes,weights,z)
                p=poly(nodes)
                cost=sum(s*abs(c) for s,c in zip(sigma,poly_mul(p,p)))
                ci=[sum(s*abs(c) for s,c in zip(sigma,poly_mul(poly([b for b in nodes if b!=a]),p))) for a in nodes]
                eta=xi*d2/cost
                exact,_=solve_grid(nodes,weights,z,{j:eta*sigma[j] for j in range(1,9)})
                leading=xi/(1+xi)
                correction=-2*leading**2*sum(v*(z-a)*c/cost for v,a,c in zip(pi,nodes,ci))
                eps2=max((z-a)**2*v for a,v in zip(nodes,pi))
                out.append(dict(design=scenario,h=h,xi=xi,eta=eta,omega=omega,mass=exact,
                                eps2=eps2,leading=leading,correction=correction,
                                error0=abs(exact/omega-leading),error1=abs(exact/omega-leading-correction)))
    return out

def optical_shape():
    lower,upper=bands(load_counts()[100000,1])
    return [(b-a)/(upper[0]-lower[0]) for a,b in zip(lower,upper)]

def measured_widths():
    # Measured ratio intervals are translated to noiseless synthetic centers.
    # These inherited widths do not assign a confidence level to the new laws.
    data=load_counts()
    out=[]
    for budget in (12800,100000):
        l,u=bands(data[budget,1])
        widths=[(b-a)/2 for a,b in zip(l,u)]
        for group,x,w,z in [
            ('two nearby',[F(84,100),F(87,100)],[F(1,2),F(1,2)],F(855,1000)),
            ('unequal weights',[F(84,100),F(87,100)],[F(1,4),F(3,4)],F(8625,10000)),
            ('two separated pairs',[F(45,100),F(46,100),F(85,100),F(86,100)],
             [F(j,1000) for j in (1,1,499,499)],F(855,1000))]:
            for n in [2*len(x),9]:
                s=max(abs(moment(x,w,j)-z**j)/widths[j-1] for j in range(1,n+1))
                assert s<=1 # A=1 exactly, in all the stated bands.
                omega,d2,pi=geometry(x,w,z)
                p=poly(x)
                cost=sum(widths[j-1]*abs(c) for j,c in enumerate(poly_mul(p,p)) if j>0)
                out.append(dict(photons=budget,design=group,n=n,widths=list(widths[:n]),min_scale_single=s,
                                leading_corner_xi=cost/d2,omega=omega,exact=F(1)))
    return out

def encode(obj):
    return str(obj) if isinstance(obj,F) else obj
def run():
    records=dict(cluster=cluster_sweep(),separated=separated_sweep(),semisynthetic=measured_widths())
    return records
if __name__=='__main__':
    out=run()
    (HERE/'finite-results.json').write_text(json.dumps(out,default=encode,indent=2)+'\n',encoding='utf-8')
    for key,rows in out.items():print(key,len(rows))

"""Synthetic resolution map, known-spectrum comparison and sampling design."""
from pathlib import Path
import json
import time
from fractions import Fraction as F

import numpy as np
from numpy.polynomial import Polynomial
from scipy.optimize import least_squares, linprog, nnls
from certificate import LEFT,RIGHT,check,correction

HERE=Path(__file__).resolve().parent
TRUTH_CENTER=F(1,2)


def envelope(g,w,eta,times,perturb=None):
    true={TRUTH_CENTER-g:w,TRUTH_CENTER+g:1-w}
    exact=[sum(p*x**d for x,p in true.items()) for d in times]
    center=[v+eta*e for v,e in zip(exact,perturb or [0]*len(times))]
    eu=float(eta); y=np.array(center,dtype=float)
    # Inset bands for the proposal only. Exact mixtures below certify the original bands.
    grid=sorted({F(i,400) for i in range(1,401)}|{F(1,1000000),LEFT,RIGHT}|true.keys())
    def target(x): return LEFT<=x<=RIGHT
    lower,upper=F(0),F(1)
    for step in range(7):
        a=np.array(grid,dtype=float); A=a[None,:]**np.array(times)[:,None]
        label=np.array([int(target(x)) for x in grid])
        sol=linprog(-label,A_ub=np.r_[A,-A],b_ub=np.r_[y+eu*(1-1e-6),-y+eu*(1-1e-6)],
                    A_eq=np.ones((1,len(a))),b_eq=[1.],bounds=(0,None),method='highs-ds',
                    options={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9})
        if not sol.success: raise ValueError(sol.message)
        weights={x:F(round(float(p)*10**12),10**12) for x,p in zip(grid,sol.x) if p>1e-13}
        key=max(weights,key=weights.get); weights[key]+=1-sum(weights.values())
        # Make the witness feasible even after finite-precision solution/rounding.
        mix=F(1)
        for t,y0,y1 in zip(times,exact,center):
            a0=y0-y1; a1=sum(p*x**t for x,p in weights.items())-y1
            if a1>eta: mix=min(mix,(eta-a0)/(a1-a0))
            if a1 < -eta: mix=min(mix,(-eta-a0)/(a1-a0))
        trial={x:mix*weights.get(x,0)+(1-mix)*true.get(x,0) for x in set(weights)|set(true)}
        low=sum((p for x,p in trial.items() if target(x)),F(0))
        poly=[F(0)]*(max(times)+1); poly[0]=F(str(-sol.eqlin.marginals[0])).limit_denominator(10**8)
        dual=-sol.ineqlin.marginals; n=len(times)
        for t,b in zip(times,dual[:n]-dual[n:]): poly[t]=F(str(float(b))).limit_denominator(10**8)
        high=min(F(1),poly[0]+correction(poly)+sum(poly[t]*m+abs(poly[t])*eta for t,m in zip(times,center)))
        if step==0 or low>lower: lower,primal=low,trial
        if step==0 or high<upper: upper,majorant=high,poly
        if float(upper-lower)<0.00005: break
        roots=Polynomial(list(map(float,poly))).deriv().roots()
        extra={F(str(v.real)).limit_denominator(10**7) for v in roots if abs(v.imag)<1e-7 and 0<v.real<1}
        # The endpoint X=0 is represented from the physical side.
        new=set(grid)|extra
        if len(new)==len(grid): break
        grid=sorted(new)
    case=dict(g=str(g),fraction=str(w),eta=str(eta),times=times,readings=list(map(str,center)),
              witness=[[str(x),str(p)] for x,p in sorted(primal.items()) if p],majorant=list(map(str,majorant)),
              lower=str(lower),upper=str(upper))
    check(case)
    return case


def fits(y,eta,times,grid_size=200):
    t=np.asarray(times); y=np.asarray(y); grid=np.linspace(1/grid_size,1,grid_size)
    A=grid[None,:]**t[:,None]; D=np.diff(np.eye(len(grid)),axis=0)
    records={}
    def report(x,p,seconds):
        pred=(x[None,:]**t[:,None])@p
        return dict(window_fraction=float(p[(x>=.45-1e-12)&(x<=.55+1e-12)].sum()),
                    max_residual=float(np.max(np.abs(y-pred))),seconds=seconds,
                    support=int(np.sum(p>1.e-7)),survival=x[p>1.e-7].tolist(),weights=p[p>1.e-7].tolist())
    def solve(lam):
        rows=[A,100*np.ones((1,len(grid)))]; rhs=[y,[100.]]
        if lam: rows.append(np.sqrt(lam)*D); rhs.append(np.zeros(D.shape[0]))
        p,_=nnls(np.vstack(rows),np.concatenate(rhs),maxiter=5000); return p/p.sum()
    start=time.perf_counter(); p=solve(0); records['NNLS']=report(grid,p,time.perf_counter()-start)
    start=time.perf_counter(); candidates=[]
    for lam in np.logspace(-8,3,23):
        p=solve(lam)
        if np.max(np.abs(A@p-y))<=eta: candidates.append((lam,p))
    if not candidates: raise ValueError('No feasible regularized candidate')
    lam,p=candidates[-1]; records['Tikhonov']=report(grid,p,time.perf_counter()-start); records['Tikhonov']['lambda']=lam
    start=time.perf_counter(); best=None
    for x0 in ([a,b,w] for a in (.1,.3,.45) for b in (.55,.7,.9) for w in (.25,.75)):
        sol=least_squares(lambda theta: theta[2]*theta[0]**t+(1-theta[2])*theta[1]**t-y,
                          x0,bounds=([1e-7,1e-7,0],[1,1,1]),ftol=1e-13,xtol=1e-13,gtol=1e-13)
        if best is None or sol.cost<best.cost: best=sol
    a,b,p=best.x; records['Two rates']=report(np.array([a,b]),np.array([p,1-p]),time.perf_counter()-start)
    return records


def main():
    gs=list(map(F,['0.07','0.10','0.15','0.20','0.25','0.30']))
    ws=list(map(F,['0.10','0.25','0.50'])); errors=list(map(F,['0.0005','0.001','0.002','0.005','0.01']))
    cases=[envelope(g,w,e,[1,2,3,4]) for w in ws for g in gs for e in errors]
    fixed=[envelope(F('0.2'),F('0.25'),F('0.002'),times) for times in ([1,2],[1,2,3,4],*[ [1,2,3,4,j] for j in range(5,21)])]
    noisy=envelope(F('0.2'),F('0.25'),F('0.002'),[1,2,3,4],list(map(F,['0.35','-0.5','0.25','-0.2'])))
    fit=fits([float(F(z)) for z in noisy['readings']],.002,noisy['times'])
    out={'window_survival':['9/20','11/20'],'cases':cases+fixed+[noisy],'map_rows':len(cases),'design_rows':len(fixed)}
    (HERE/'envelopes.json').write_text(json.dumps(out,indent=1)+'\n')
    (HERE/'fits.json').write_text(json.dumps(fit,indent=2)+'\n')
    for a in fixed+[noisy]: print(a['times'],*(round(x,6) for x in check(a)))
    for k,v in fit.items(): print(k,v['window_fraction'],v['max_residual'],v['support'],v['seconds'])
    print('Max certificate gap',max(float(F(a['upper'])-F(a['lower'])) for a in out['cases']))

if __name__=='__main__': main()

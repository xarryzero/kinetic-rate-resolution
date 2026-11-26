"""Fit the original tablet readings using three standard positive-spectrum estimators.

The same four sample mean readings and unweighted squared-error loss are used
throughout. Fits are numerical estimates. Rejection of the calibrated box and
the continuum least-squares minimum are certified by tablet_calibration.py.
"""
import json
from pathlib import Path
import numpy as np
from scipy.optimize import least_squares, linprog
from tablet_calibration import data, TIMES

HERE=Path(__file__).resolve().parent
T=np.array(TIMES)
LAMBDAS=(0.0,1e-6,1e-4,1e-3,1e-2,1e-1)


def fit_simplex(A, y, penalty):
    """Active-set solve of normalized nonnegative quadratic least squares."""
    n=A.shape[1]
    G=A.T@A+penalty*np.eye(n)
    rhs=A.T@y
    start=int(np.argmin(((A-y[:,None])**2).sum(axis=0)))
    active=[start]
    w=np.zeros(n)
    w[start]=1
    for _ in range(10*n):
        a=np.array(active)
        k=len(a)
        system=np.zeros((k+1,k+1))
        system[:-1,:-1]=G[np.ix_(a,a)]
        system[-1,:-1]=system[:-1,-1]=1
        target=np.linalg.lstsq(system,np.r_[rhs[a],1.],rcond=1e-14)[0][:-1]
        if target.min() < -1e-12:
            old=w[a].copy()
            hit=target<0
            step=np.min(old[hit]/(old[hit]-target[hit]))
            w[a]=old+step*(target-old)
            active=[j for j in active if w[j]>1e-13]
            w[w<=1e-13]=0
            continue
        w[:]=0
        w[a]=np.maximum(target,0)
        w/=w.sum()
        grad=G@w-rhs
        residual=grad-grad@w
        if residual.min()>=-1e-10:
            return w
        j=int(residual.argmin())
        if j in active:
            raise RuntimeError("active-set KKT residual")
        active.append(j)
    raise RuntimeError("iteration limit")


def summarize(k, w, y, h):
    a=np.exp(-T[:,None]*k[None,:])
    residual=a@w-y
    mask=(k<=0.008)|(k>=0.032)
    return dict(rmse_pp=float(100*np.sqrt(np.mean(residual**2))),
                target_fraction=float(w[mask].sum()),support_above_1e_7=int((w>1e-7).sum()),
                max_calibrated_error_ratio=float(np.max(np.abs(residual)/h)))


def grid_results(size,y,raw,width):
    k=np.geomspace(.001,.1,size)
    dlog=np.log(k[1]/k[0])
    A=np.exp(-T[:,None]*k[None,:])
    result=[]
    for lam in LAMBDAS:
        w=fit_simplex(A,y,lam/dlog)
        # Hold out all four entries of the same tablet per fold.
        predicted=np.vstack([A@fit_simplex(A,(len(raw)*y-v)/(len(raw)-1),lam/dlog) for v in raw])
        loss=float(np.mean((predicted-raw)**2))
        res=dict(lambda_zero_order=lam,grid_size=size,loo_mse=loss,**summarize(k,w,y,width))
        result.append(res)
    cv=min(result,key=lambda record:record['loo_mse'])
    return dict(fits=result,loo_selected_lambda=cv['lambda_zero_order'])


def fit_two(y):
    # Parameterize each rate by log-rate. Ordering is immaterial to the fitted law.
    def residual(w):
        p=w[2]
        k=np.exp(w[:2])
        return p*np.exp(-T*k[0])+(1-p)*np.exp(-T*k[1])-y
    trials=[]
    for k1 in (.004,.01,.015):
        for k2 in (.019,.03,.07):
            for p in (.3,.7):
                trial=least_squares(residual,[np.log(k1),np.log(k2),p],
                  bounds=([np.log(.001),np.log(.001),0],[np.log(.1),np.log(.1),1]),
                  ftol=1e-13,gtol=1e-13,xtol=1e-13,max_nfev=1000)
                trials.append(trial)
    best=min(trials,key=lambda trial:trial.cost)
    rates=np.exp(best.x[:2])
    weights=np.array([best.x[2],1-best.x[2]])
    return rates,weights


def main():
    _,rr,_=data()
    raw=np.array(rr,dtype=float)
    y=raw.mean(axis=0)
    from fractions import Fraction
    reference=json.loads((HERE/'calibrated-results.json').read_text())
    width=np.array(list(map(float,map(Fraction,reference['simultaneous_halfwidths']))))
    rates,weights=fit_two(y)
    two=summarize(rates,weights,y,width)
    assert abs(two['rmse_pp']-100*float(reference['least_squares']['rmse_fraction'][0]))<1e-6
    # Independent direct LP in probability coordinates, with an additional
    # band-width variable and no Jensen/calculus certificate supplied to the solver.
    mesh=np.linspace(0.,1.,2001)
    W=mesh[None,:]**(T[:,None]/30)
    constraints=np.column_stack((np.vstack((W,-W)),-np.ones(8)))
    lp=linprog(np.r_[np.zeros(len(mesh)),1.],A_ub=constraints,b_ub=np.r_[y+width,width-y],
               A_eq=np.r_[np.ones(len(mesh)),0.][None,:],b_eq=[1.],bounds=(0,None),method="highs")
    assert lp.success
    gap=float(reference['minimum_additional_common_halfwidth'][0])
    assert abs(lp.fun-gap)<1e-6
    two.update(rates=rates.tolist(),weights=weights.tolist(),number_of_starts=18)
    result=dict(grid_range_per_minute=[.001,.1],time_minutes=list(TIMES),
                zero_order_penalty="lambda*sum(bin_mass^2)/delta_log_k",
                grids=[grid_results(size,y,raw,width) for size in (61,121)],
                two_rate=two,grid_lp_extra_halfwidth=float(lp.fun),grid_lp_survival_nodes=len(mesh))
    assert all(r['max_calibrated_error_ratio']>1 for grid in result['grids'] for r in grid['fits'])
    (HERE/'fit-results.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    for grid in result['grids']:
        for fit in grid['fits']:
            print(fit)
        print("LOO selection",grid['loo_selected_lambda'])
    print("Two-rate", two)


if __name__=="__main__":
    main()

"""Reconstruct the finite-support witnesses and polynomial bounds from gate counts."""
import json
from time import perf_counter
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog, nnls, least_squares, minimize_scalar
from certify import HERE, STEP, bands, bound, load_counts, nonnegative, outward_exp, regions, verify

def solve(counts,n,target,bias=F(0),rows=None):
    lo,hi=bands(counts,bias,rows);l=np.array(list(map(float,lo)));u=np.array(list(map(float,hi)))
    aa,bb=outward_exp(STEP),outward_exp(STEP/8)
    xs=sorted(set([F(i,4000) for i in range(4001)] + [aa[0],bb[1]]))
    x=np.array(list(map(float,xs)))
    d=np.array([v<=aa[0] or (target=='outside' and v>=bb[1]) for v in xs],float)
    P=x[None,:]**np.arange(1,10)[:,None]
    result=linprog(-d,A_ub=np.r_[P,-P],b_ub=np.r_[u-1e-7,-l-1e-7],A_eq=np.ones((1,len(x))),b_eq=[1],bounds=(0,None),method='highs')
    assert result.success
    i=np.where(result.x>1e-11)[0];nodes=[xs[j] for j in i]
    w=[F(round(z*10**12),10**12) for z in result.x[i]]; w[np.argmax(w)]+=1-sum(w)
    primal=sum(ww for ww,j in zip(w,i) if d[j])
    multipliers=-result.ineqlin.marginals
    co=[-result.eqlin.marginals[0],*(multipliers[:9]-multipliers[9:])]
    poly=[F(round(v*10**12),10**12) for v in co]
    for delta in [F(1,10**i) for i in range(9,3,-1)]:
        audit=[poly[0]+delta,*poly[1:]]
        if all(nonnegative([audit[0]-h,*audit[1:]],a,b) for a,b,h in regions(target)): break
    c=dict(photons=n,target=target,rows=rows,bias=str(bias),nodes=list(map(str,nodes)),weights=list(map(str,w)),polynomial=list(map(str,audit)),primal=str(primal));c['dual']=str(bound(c,lo,hi))
    verify(c,counts)
    return c

def controls(counts):
    lows,ups=bands(counts);l=np.array(list(map(float,lows)));u=np.array(list(map(float,ups)));x=np.exp(-float(STEP)/np.array([.48,4.03,np.inf]))
    means=x[None,:]**np.arange(1,10)[:,None]
    # Find an interior feasible mixture at the independently reported pure-dye lifetimes.
    m=np.r_[means,-means];f=linprog([0,0,0,-1],A_ub=np.c_[m,np.ones(18)],b_ub=np.r_[u,-l],A_eq=[[1,1,1,0]],b_eq=[1],bounds=(0,None))
    if not f.success:return None
    w=[F(round(z*10**7),10**7) for z in f.x[:3]]; w[np.argmax(w)]+=1-sum(w)
    iv=[outward_exp(STEP/F('.48')) if STEP<=F('.48') else tuple(y**2 for y in outward_exp(STEP/F('.96'))),outward_exp(STEP/F('4.03')),(F(1),F(1))]
    for j,(lo,up) in enumerate(zip(lows,ups),1):
        assert lo<=sum(ww*v[0]**j for ww,v in zip(w,iv))<=sum(ww*v[1]**j for ww,v in zip(w,iv))<=up
    return list(map(float,w))

def main():
    data=load_counts(); certs=[]; out={}
    for n in [12800,100000]:
        row=data[(n,1)]
        measures=[solve(row,n,t) for t in ('fast','outside')]
        certs+=measures
        stats=[]
        fixed=0
        for r in range(1,301):
            counts=data[n,r];l,u=bands(counts)
            stats.append([float(bound(c,l,u)) for c in measures])
            fixed+=controls(counts) is not None
        out[n]=dict(first_draw_counts=row,reference_mixture_weights=controls(row),compatible_reference_count=fixed,first_draw_sharp_boxes={c['target']:[float(F(c['primal'])),float(F(c['dual']))] for c in measures},upper_certificate_reuse_quantiles_05_50_95=np.quantile(stats,[.05,.5,.95],axis=0).tolist())
    (HERE/'certificates.json').write_text(json.dumps(certs,indent=2)+'\n')
    (HERE/'results.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()

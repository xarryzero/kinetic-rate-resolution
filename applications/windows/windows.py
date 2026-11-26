"""Propose spectra and dual polynomials for finite-band lifetime windows."""
import argparse
import json
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from check_windows import (BUDGETS,CENTER,DESIGNS,GOALS,HERE,MAX_GAP,WIDTHS,WIDTH_TOL,
                           bands,bound,key,limits,load_counts,nonnegative,primal_score,
                           reviewer,segments,verify_certificate)

def certificate(data,n,design,h,target,mesh=2200):
    lo,hi=bands(data[n,1],rows=DESIGNS[design])
    (al,ah),(bl,bh)=limits(h)
    def rewarded(x):
        if target=='inside': return (CENTER-h<0 or x>ah) and x<bl
        return (CENTER-h>=0 and x<=al) or x>=bh
    def record(nodes,weights,poly):
        c=dict(n=n,design=design,h=str(h),target=target,nodes=list(map(str,nodes)),weights=list(map(str,weights)),polynomial=list(map(str,poly)))
        c['p']=str(sum(w for x,w in zip(nodes,weights) if rewarded(x)))
        c['d']=str(min(F(1),bound(c,lo,hi)))
        return c
    for xx,ww in [([F('.85')],[F(1)]),([F('.73'),F('.902')],[F('.41'),F('.59')])]:
        if all(rewarded(x) for x in xx) and all(l<=sum(w*x**j for x,w in zip(xx,ww))<=u for j,(l,u) in enumerate(zip(lo,hi),1)):
            return record(xx,ww,[1]+[0]*9)
    tweak=F(1,10**10)
    sites=sorted(x for x in ({F(i,mesh) for i in range(1,mesh)} | {tweak,1-tweak,al-tweak,ah+tweak,bl-tweak,bh+tweak,F('.85'),F('.73'),F('.902')}) if 0<x<1)
    x=np.array(list(map(float,sites)))
    powers=x[None,:]**np.arange(1,10)[:,None]
    ind=np.array([int(rewarded(s)) for s in sites])
    res=linprog(-ind,A_ub=np.r_[powers,-powers],b_ub=np.r_[list(map(float,hi)),-np.array(list(map(float,lo)))]-3e-8,A_eq=np.ones((1,len(x))),b_eq=[1.],bounds=(0,None),method='highs',options={'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9})
    if not res.success: raise ArithmeticError((h,target,res.message))
    use=np.flatnonzero(res.x>1e-10)
    w=[F(round(v*10**13),10**13) for v in res.x[use]]
    w[w.index(max(w))]+=1-sum(w)
    nodes=[sites[i] for i in use]
    if all(rewarded(x) for x in nodes): return record(nodes,w,[1]+[0]*9)
    coef=-res.ineqlin.marginals
    raw=[-res.eqlin.marginals[0],*(coef[:9]-coef[9:])]
    poly=[F(round(v*10**12),10**12) for v in raw]
    for delta in map(F,('0.000000001','0.00000001','0.0000001','0.000001','0.00001','0.00005','0.0002','0.0008')):
        a=[poly[0]+delta,*poly[1:]]
        if all(nonnegative([a[0]-v,*a[1:]],F(i),F(j)) for i,j,v in segments(h,target)):
            c=record(nodes,w,a)
            if F(c['d'])-F(c['p'])<=MAX_GAP: return c
    if mesh<8000: return certificate(data,n,design,h,target,2*mesh)
    raise ArithmeticError((n,design,h,target,'certificate gap'))

def main(folder):
    data=load_counts()
    cs={};rows=[];thresholds=[]
    def get(n,design,h,target):
        k=n,design,h,target
        if k not in cs: cs[k]=certificate(data,n,design,h,target)
        c=cs[k];p,d=F(c['p']),F(c['d'])
        return (p,d) if target=='inside' else (1-d,1-p)
    for n in BUDGETS:
        for design in DESIGNS:
            for h in WIDTHS:
                lo=get(n,design,h,'outside');up=get(n,design,h,'inside')
                rows.append(dict(n=n,design=design,h=str(h),min=list(map(str,lo)),max=list(map(str,up))))
            print(n,design,[(float(F(r['h'])),round(float(F(r['min'][0])),2)) for r in rows if r['n']==n and r['design']==design],flush=True)
        for goal in GOALS:
            last=WIDTHS[0]
            for h in WIDTHS[1:]:
                if get(n,'all',h,'outside')[0]>=goal:
                    break
                if get(n,'all',h,'outside')[1]<goal:
                    last=h
            else:
                if n==12800 and goal==F(3,4):
                    thresholds.append(dict(n=n,goal=str(goal),status='no finite half-width',background='13/50',survival='73/100'))
                    continue
                raise ArithmeticError(('unattained in menu',n,str(goal)))
            while h-last>WIDTH_TOL:
                middle=(last+h)/2
                low,high=get(n,'all',middle,'outside')
                if low>=goal: h=middle
                elif high<goal: last=middle
                else:
                    # Find strict lower and upper witnesses away from the rounding boundary.
                    left=middle-WIDTH_TOL/2;right=middle+WIDTH_TOL/2
                    assert get(n,'all',left,'outside')[1]<goal<=get(n,'all',right,'outside')[0]
                    last,h=left,right
            thresholds.append(dict(n=n,goal=str(goal),lower=str(last),upper=str(h)))
    folder.mkdir(parents=True,exist_ok=True)
    (folder/'window_certificates.json').write_text(json.dumps(list(cs.values()),indent=1)+'\n')
    (folder/'window_summary.json').write_text(json.dumps(dict(reviewer=reviewer(data),windows=rows,thresholds=thresholds),indent=1)+'\n')
    print(thresholds,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--output-dir',type=Path,default=HERE)
    main(p.parse_args().output_dir)

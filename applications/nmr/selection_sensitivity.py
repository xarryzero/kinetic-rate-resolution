"""Coverage sensitivity allowing selection of any half-second step from 1 through 9."""
import csv,json
from fractions import Fraction as F
from pathlib import Path
from scipy.stats import t
import analyse as nmr

def all_nine(b):
    import numpy as np
    from scipy.optimize import linprog
    nodes=[F(1,4096*1000)]+[F(i,4096) for i in range(1,4097)]
    x=np.asarray(nodes,dtype=float); M=x[None,:]**np.arange(1,10)[:,None]
    l,u=map(np.asarray,zip(*[(float(l),float(u)) for l,u in b]))
    res=linprog(np.zeros(len(x)),A_ub=np.r_[M,-M],b_ub=np.r_[u-1e-7,-l-1e-7],
                A_eq=[np.ones(len(x))],b_eq=[1],method='highs')
    if res.success:
        idx=np.flatnonzero(res.x>1e-10)
        xx=[nodes[i] for i in idx]
        ww=[F(round(res.x[i]*1e11),10**11) for i in idx]
        ww[np.argmax(ww)]+=1-sum(ww)
        assert min(ww)>0 and all(lo<=sum(w*x**j for w,x in zip(ww,xx))<=hi for j,(lo,hi) in enumerate(b,1))
        return {'status':'feasible','witness':nmr.atom_json(xx,ww)}
    bb=[(F(1),F(1))]+b
    for j in range(1,9):
        for k in range(j+1,10):
            if bb[j][0]>0 and bb[j][0]**k>bb[k][1]**j:
                return {'status':'incompatible by Jensen','j':j,'k':k}
    raise ValueError('unresolved')

def main():
    root=Path(__file__).resolve().parent
    nmr.Q=F(8)
    nmr.LAGS=tuple(400*i for i in range(10))
    with (root/'echo_windows.csv').open(encoding='utf-8') as f:rows=list(csv.DictReader(f))
    out={'critical_t':8,'family_size':36,'coverage_lower':1-72*t.sf(8,4),'samples':{}}
    for name in dict.fromkeys(r['sample'] for r in rows):
        x,b=nmr.fixed_bands([r for r in rows if r['sample']==name])
        l1,u1=b[0]; l2,u2=b[1]; v=max(F(0),l2-u1**2)
        three=nmr.certify_max(b[:3],(1,2,3))
        four=nmr.certify_max(b[:3]+[b[8]],(1,2,3,9))
        out['samples'][name]={'rational_bands':[list(map(str,p)) for p in b], 'variance_lower':float(v),
          'mono_plus_floor_min':float(v/(1-2*u1+l2)) if v else 0,'late_upper':float(b[8][1]),'third_order_floor_lower':float(max(F(0),(b[2][0]-u1**3)/(1-u1**3))),'three_read':three,'four_read':four,'all_nine':all_nine(b)}
        print(name,float(v),three.get('optimum_enclosure'),four.get('optimum_enclosure'))
    (root/'selection_sensitivity.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
if __name__=='__main__':main()

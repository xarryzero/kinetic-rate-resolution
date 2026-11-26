"""Recompute references for the historical open interval (1,8) ns from gate counts."""
import json
from fractions import Fraction as F
from statistics import median
from check_windows import BUDGETS,CENTER,HERE,bands,bound,exp_interval,load_counts
from certify import verify

def feasibility(lo,hi,a,b):
    # For q short dye, bound every moment using outward control-lifetime enclosures.
    left,right=F(0),F(1)
    for j,(l,u) in enumerate(zip(lo,hi),1):
        left=max(left,(b[1]**j-u)/(b[1]**j-a[1]**j))
        right=min(right,(b[0]**j-l)/(b[0]**j-a[0]**j))
    return left<=right

def result():
    folder=HERE.parent/'optical';data=load_counts()
    certs=json.loads((folder/'robustness_certificates.json').read_text())
    designated=json.loads((folder/'certificates.json').read_text())
    short,long=exp_interval(F('.48')),exp_interval(CENTER)
    out={}
    for n in BUDGETS:
        single=next(c for c in designated if c['photons']==n and c['target']=='outside')
        verify(single,data[n,1])
        lookup=[c for c in certs if c['target']=='outside' and c['photons']==n and F(c['bias'])==0]
        assert len(lookup)==10
        for c in lookup:verify(c,data[n,c['draw']])
        results=[];feasible=0
        for i in range(1,301):
            lo,hi=bands(data[n,i])
            results.append(max(F(0),1-min(bound(c,lo,hi) for c in lookup)))
            feasible+=feasibility(lo,hi,short,long)
        assert feasible==300
        lo,hi=bands(data[n,1])
        assert all(l<=long[0]**j<=long[1]**j<=u for j,(l,u) in enumerate(zip(lo,hi),1))
        out[str(n)]=dict(single=str(max(0,1-F(single['dual']))),median=str(median(results)),feasible=feasible,reference_only=True)
    return out

if __name__=='__main__':
    print(result())

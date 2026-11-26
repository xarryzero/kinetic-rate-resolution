"""Verify exact continuous-axis bounds on the mass of an open lifetime window."""
import argparse
import json
import sys
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'optical'))
from certify import STEP, bands, bound, load_counts, nonnegative, outward_exp

CENTER = F('4.03')
DESIGNS = {'early': [1,3,5], 'late': [1,3,5,9], 'all': list(range(1,10))}
BUDGETS = (12800,100000)
GOALS = tuple(map(F, ('.1','.25','.5','.75')))
WIDTHS = tuple(map(F, ('.025','.1','.25','.5','1','1.5','2','2.25','2.5','2.75','3','3.25','3.5','3.75','4','4.10','5','8','12','32')))
MAX_GAP = F('0.001')
WIDTH_TOL = F('0.025')

def exp_interval(tau):
    if tau<=0: return F(0),F(0)
    arg=STEP/tau
    exponent=1
    while arg>1:
        arg/=2
        exponent*=2
    lo,hi=outward_exp(arg)
    grid=10**14
    return F((lo**exponent*grid).__floor__(),grid),F((hi**exponent*grid).__ceil__(),grid)

def limits(width):
    if width<=0: raise ValueError(width)
    return exp_interval(CENTER-width),exp_interval(CENTER+width)

def primal_score(x, width, target):
    (al,ah),(bl,bh)=limits(width)
    if target=='inside':
        return (CENTER-width<0 or x>ah) and x<bl
    return ((CENTER-width>=0 and x<=al) or x>=bh)

def segments(width, target):
    (al,ah),(bl,bh)=limits(width)
    if target=='inside':
        left,right=al,bh
        return [(F(0),left,0),(left,right,1),(right,F(1),0)]
    if CENTER-width<0: return [(0,bl,0),(bl,1,1)]
    return [(0,ah,1),(ah,bl,0),(bl,1,1)]

def verify_certificate(cert, counts):
    width=F(cert['h'])
    n,design,target=cert['n'],cert['design'],cert['target']
    assert design in DESIGNS and target in ('inside','outside') and n in BUDGETS
    lo,hi=bands(counts[n,1],rows=DESIGNS[design])
    x=list(map(F,cert['nodes']));w=list(map(F,cert['weights']))
    assert len(x)==len(w)>0 and sum(w)==1 and min(w)>=0 and all(0<v<1 for v in x)
    assert all(l<=sum(p*v**j for p,v in zip(w,x))<=u for j,(l,u) in enumerate(zip(lo,hi),1))
    p=sum(a for a,v in zip(w,x) if primal_score(v,width,target))
    poly=list(map(F,cert['polynomial']))
    assert len(poly)==10
    for a,b,level in segments(width,target):
        assert nonnegative([poly[0]-level,*poly[1:]],F(a),F(b)),(cert['h'],cert['target'])
    d=min(F(1),bound(cert,lo,hi))
    assert 0<=p<=d and d-p<=MAX_GAP,(n,design,width,target,float(d-p))
    assert p==F(cert['p']) and d==F(cert['d'])
    return (p,d) if target=='inside' else (1-d,1-p)

def reviewer(counts):
    lo,hi=bands(counts[100000,1])
    weights=[F('.41'),F('.59')]; nodes=[F('.73'),F('.902')]
    assert nodes[0]<exp_interval(F(2))[0] and nodes[1]>exp_interval(F(6))[1]
    records=[]
    for j,(l,u) in enumerate(zip(lo,hi),1):
        m=sum(p*v**j for p,v in zip(weights,nodes))
        assert l<m<u
        records.append(dict(gate=j,lower=str(l),moment=str(m),upper=str(u),margin=str(min(m-l,u-m)),normalized_margin=str(min(m-l,u-m)/(u-l))))
    return records

def key(c): return c['n'],c['design'],F(c['h']),c['target']

def check_outputs(folder):
    data=load_counts()
    certs=json.loads((folder/'window_certificates.json').read_text())
    summary=json.loads((folder/'window_summary.json').read_text())
    assert summary['reviewer']==reviewer(data)
    enclosures={key(c):verify_certificate(c,data) for c in certs}
    assert len(enclosures)==len(certs)
    rows=summary['windows']
    assert {(r['n'],r['design'],F(r['h'])) for r in rows}=={(n,d,h) for n in BUDGETS for d in DESIGNS for h in WIDTHS}
    for r in rows:
        for target,col in [('inside','max'),('outside','min')]:
            assert tuple(map(F,r[col]))==enclosures[(r['n'],r['design'],F(r['h']),target)]
    assert {(u['n'],F(u['goal'])) for u in summary['thresholds']}=={(n,g) for n in BUDGETS for g in GOALS}
    for u in summary['thresholds']:
        if 'status' in u:
            assert u['status']=='no finite half-width'
            lo,hi=bands(data[u['n'],1]);x=F(u['survival']);w=F(u['background'])
            assert 0<x<1 and 1-F(u['goal'])<w<=1
            assert all(l<w+(1-w)*x**j<b for j,(l,b) in enumerate(zip(lo,hi),1))
            continue
        h=F(u['lower']);H=F(u['upper']);goal=F(u['goal']);n=u['n']
        assert 0<H-h<=WIDTH_TOL
        assert enclosures[n,'all',h,'outside'][1]<goal<=enclosures[n,'all',H,'outside'][0]
    print(f'{len(certs)} continuous-axis certificate pairs; {len(rows)} nested windows; {len(summary["thresholds"])} half-width thresholds; all nine referee-witness moments passed.')

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--dir',type=Path,default=HERE)
    check_outputs(p.parse_args().dir)

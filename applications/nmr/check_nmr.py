"""Independent standard-library replay of the exported exact certificates.
The polynomial test uses interval Bernstein coefficients and no LP or mesh.
Run without Python's -O switch.
"""
from fractions import Fraction as F
from pathlib import Path
from math import comb
import csv,json

ROOT=Path(__file__).resolve().parent
QUERY=F(3,4)
def dot(xs,ys):return sum(x*y for x,y in zip(xs,ys))
def mean(xs):return sum(xs)/len(xs)
def check_fit(witness,powers,bands):
    xs=[F(a['x']) for a in witness]; ws=[F(a['w']) for a in witness]
    assert len(powers)==len(bands) and len(xs)==len(ws)>0
    assert all(0<x<=1 for x in xs) and min(ws)>0 and sum(ws)==1
    assert all(l<=dot([x**j for x in xs],ws)<=u for j,(l,u) in zip(powers,bands))
    return sum(w for x,w in zip(xs,ws) if x>=QUERY)
def bernstein_positive(c,left,right,depth=0):
    deg=len(c)-1
    power=[sum(c[j]*comb(j,k)*left**(j-k)*(right-left)**k for j in range(k,deg+1)) for k in range(deg+1)]
    bern=[sum(power[k]*F(comb(j,k),comb(deg,k)) for k in range(j+1)) for j in range(deg+1)]
    if min(bern)>=0:return
    assert depth<30 and bern[0]>=0 and bern[-1]>=0
    middle=(left+right)/2
    bernstein_positive(c,left,middle,depth+1);bernstein_positive(c,middle,right,depth+1)
def check_box(s,powers,bands):
    if s['status']!='feasible':
        assert bands[0][0]**3>bands[2][1];return
    assert check_fit(s['zero_tail_witness'],powers,bands)==0
    low=check_fit(s['witness'],powers,bands)
    coeff=list(map(F,s['dual_coefficients']))
    assert len(coeff)==len(powers)+1 and len(set(powers))==len(powers)
    cost=coeff[0]+sum(w*(u if w>=0 else l) for w,(l,u) in zip(coeff[1:],bands))
    dense=[F(0)]*(max(powers)+1)
    dense[0]=coeff[0]
    for j,v in zip(powers,coeff[1:]):dense[j]=v
    bernstein_positive(dense,F(0),QUERY);dense[0]-=1;bernstein_positive(dense,QUERY,F(1))
    assert low<=cost
    assert [float(low),float(cost)]==s['optimum_enclosure']
def main():
    with (ROOT/'echo_windows.csv').open(encoding='utf-8') as f:rows=list(csv.DictReader(f))
    rec=json.loads((ROOT/'nmr_results.json').read_text())
    for name,s in rec['samples'].items():
        bands=[tuple(map(F,z)) for z in s['rational_bands']]
        z=[]
        for j in [0,400,800,1200,3600]:
            current=[r for r in rows if r['sample']==name and int(r['offset'])==j]
            assert len(current)==16
            z.append([mean([F(r['rep'+str(i)]) for r in current]) for i in range(1,6)])
        x=z[0]
        for y,(l,u) in zip(z[1:],bands):
            def sign(p):
                d=[a-p*b for a,b in zip(y,x)]; m=mean(d)
                return m*m - F(13,2)**2*sum((a-m)**2 for a in d)/20
            assert 0<l<mean(y)/mean(x)<u and sign(l)>=0 and sign(u)>=0
            assert mean(x)**2-F(13,2)**2*sum((a-mean(x))**2 for a in x)/20>0
        l1,u1=bands[0]; l2,u2=bands[1]
        p=check_fit(s['two_read_maximizer'],(1,2),bands[:2])
        assert check_fit(s['two_read_lower_witness'],(1,2),bands[:2])==0
        b=F(s['two_read_maximizer'][1]['x'])
        assert b<QUERY and p==(u2-2*b*l1+b*b)/(QUERY-b)**2
        assert float(p)==s['two_read_max']
        assert abs(float(min(F(1),u1/QUERY))-s['one_read_sup'])<1e-15
        assert float(max(0,l2-u1**2))==s['variance_lower']
        check_box(s['three_read'],(1,2,3),bands[:3])
        check_box(s['four_read'],(1,2,3,9),bands)
        late=bands[:-1]+[(max(F(0),bands[-1][0]-F(3,100)),bands[-1][1]+F(3,100))]
        check_box(s['late_3pp_systematic'],(1,2,3,9),late)
    wider=json.loads((ROOT/'selection_sensitivity.json').read_text())
    for name,s in wider['samples'].items():
        bands=[tuple(map(F,z)) for z in s['rational_bands']]
        groups={}
        for r in rows:
            if r['sample']==name:
                groups.setdefault(int(r['offset']),[]).append([F(r['rep'+str(i)]) for i in range(1,6)])
        x=[mean(col) for col in zip(*groups[0])]
        for j,(lo,hi) in enumerate(bands,1):
            y=[mean(col) for col in zip(*groups[400*j])]
            def fi(p):
                d=[a-p*b for a,b in zip(y,x)]
                return mean(d)**2 - F(64,20)*sum((v-mean(d))**2 for v in d)
            assert lo<mean(y)/mean(x)<hi and fi(lo)>=0 and fi(hi)>=0
            assert mean(x)**2>F(64,20)*sum((v-mean(x))**2 for v in x)
        check_box(s['three_read'],(1,2,3),bands[:3])
        check_box(s['four_read'],(1,2,3,9),bands[:3]+[bands[8]])
        result=s['all_nine']
        if result['status']=='feasible':
            check_fit(result['witness'],range(1,10),bands)
        else:
            j,k=result['j'],result['k']
            assert bands[j-1][0]>0 and bands[j-1][0]**k>bands[k-1][1]**j
        floor=max(F(0),(bands[2][0]-bands[0][1]**3)/(1-bands[0][1]**3))
        assert s['third_order_floor_lower']==float(floor)
    print("PASS. Wider selection family verified from all 36 paired bands, including nine-echo feasibility or exact exclusion for all four samples.")
    print("PASS. Four controls, sixteen paired Fieller intervals, four exact two-reading maxima, nine continuous-axis enclosures and three infeasibility checks.")
if __name__=='__main__':main()

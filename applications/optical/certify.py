"""Standard-library rational verification of all-domain moment certificates."""
from fractions import Fraction as F
from math import comb, isqrt, factorial
from pathlib import Path
import csv,json

HERE = Path(__file__).resolve().parent
STEP = F('10.0067148') / 16
DIGITS = 10**12
def outward_exp(x):
    # For 0 <= x <= 1 the alternating Taylor sums enclose exp(-x).
    assert 0 <= x <= 1
    lo=sum(((-x)**i/F(factorial(i)) for i in range(22)),F(0))
    hi=lo+x**22/F(factorial(22))
    return F(int(lo*DIGITS),DIGITS), F(int(hi*DIGITS)+1,DIGITS)

def bands(row, bias=F(0), rows=None):
    lo,hi=[],[]
    for j,b in enumerate(row[1:],1):
        if rows is not None and j not in rows:
            lo.append(F(0));hi.append(F(1));continue
        n=row[0]+b
        scale=10**9
        radius=F(1+isqrt(7*scale**2//(2*n)),scale)
        p=F(b,n)
        l=max(F(0),p-radius);u=min(F(1),p+radius)
        lo.append(max(F(0), l/(1-l)-bias))
        hi.append(min(F(1),u/(1-u)+bias) if u<1 else F(1))
    return lo,hi

def evaluate(coef,x):
    ans=F(0)
    for a in reversed(coef): ans=ans*x+a
    return ans

def nonnegative(coef,a,b):
    n=len(coef)-1
    # Coefficients of p(a+(b-a)t) and of its degree-n Bernstein expansion.
    powers=[sum(coef[i]*comb(i,j)*a**(i-j) for i in range(j,n+1))*(b-a)**j for j in range(n+1)]
    base=[sum(powers[j]*F(comb(i,j),comb(n,j)) for j in range(i+1)) for i in range(n+1)]
    stack=[(base,0)]
    while stack:
        arr,depth=stack.pop()
        if min(arr)>=0: continue
        if min(arr[0],arr[-1])<0 or depth>35: return False
        left=[arr[0]];right=[arr[-1]]
        while len(arr)>1:
            arr=[(x+y)/2 for x,y in zip(arr,arr[1:])]
            left.append(arr[0]);right.append(arr[-1])
        stack.extend([(left,depth+1),(right[::-1],depth+1)])
    return True

def regions(target):
    _,a=outward_exp(STEP)
    b,_=outward_exp(STEP/8)
    return [(F(0),a,1),(a,b,0),(b,F(1),int(target=='outside'))]

def bound(cert,lo,hi):
    poly=list(map(F,cert['polynomial']))
    return poly[0]+sum(c*(u if c>0 else l) for c,l,u in zip(poly[1:],lo,hi))

def verify(cert,counts):
    lo,hi=bands(counts,F(cert.get("bias","0")),cert.get("rows")); t=cert['target'];poly=list(map(F,cert['polynomial']))
    assert t in ['fast','outside'] and len(poly)==10
    for a,b,h in regions(t):
        assert nonnegative([poly[0]-h,*poly[1:]],a,b), (cert['target'],a,b)
    xs=list(map(F,cert['nodes'])); ws=list(map(F,cert['weights']))
    assert len(xs)==len(ws)>0
    assert all(0<=x<=1 for x in xs) and all(w>=0 for w in ws) and sum(ws)==1
    for i,(l,u) in enumerate(zip(lo,hi),1):
        mom=sum(w*x**i for w,x in zip(ws,xs));assert l<=mom<=u
    a,_=outward_exp(STEP);_,b=outward_exp(STEP/8)
    primal=sum(w for w,x in zip(ws,xs) if x<=a or (t=='outside' and x>=b))
    dual=bound(cert,lo,hi)
    assert primal==F(cert['primal']) and dual==F(cert['dual'])
    assert 0<=dual-primal<F('0.0001')
    return float(primal),float(dual)

def load_counts():
    with (HERE/'gate_counts.csv').open() as src:
        return {(int(r[0]),int(r[1])):list(map(int,r[2:])) for r in list(csv.reader(src))[1:]}

if __name__=='__main__':
    certs=json.loads((HERE/'certificates.json').read_text()); data=load_counts()
    for cert in certs:
        print(cert['photons'],cert['target'],*verify(cert,data[(cert['photons'],1)]))

    for name in ('robustness_certificates.json','gate_design_certificates.json'):
        collection=json.loads((HERE/name).read_text())
        for cert in collection:
            verify(cert,data[cert['photons'],cert.get('draw',1)])
        print(name,len(collection),'rational certificates passed')
    for n in (12800,100000):
        lo,hi=bands(data[n,1]); x=F(17,20)
        assert all(l<=x**j<=u for j,(l,u) in enumerate(zip(lo,hi),1))
    print('One 3.8483 ns pure-rate law fits both index-1 boxes (x=17/20 exactly).')
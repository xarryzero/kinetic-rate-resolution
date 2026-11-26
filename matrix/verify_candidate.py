"""Check rational primal laws and dual polynomials using exact Sturm arithmetic."""
from fractions import Fraction as F
import json
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Certificate verification requires Python assertions to be enabled.")

def trim(p):
    p=list(p)
    while p and not p[-1]:
        p.pop()
    return p


def polydiv(p,q):
    p=trim(p)
    q=trim(q)
    if not q:
        raise ZeroDivisionError
    result=[F(0)]*max(0,len(p)-len(q)+1)
    while len(p)>=len(q):
        j=len(p)-len(q)
        t=p[-1]/q[-1]
        result[j]=t
        for i,c in enumerate(q):
            p[i+j]-=t*c
        p=trim(p)
    return trim(result),p


def gcd(p,q):
    while q:
        p,q=q,polydiv(p,q)[1]
    return [v/p[-1] for v in p] if p else []


def quotient(p,q):
    a,r=polydiv(p,q)
    assert not r
    return a


def derivative(p):
    return trim([i*p[i] for i in range(1,len(p))])


def val(p,x):
    value=F(0)
    for c in reversed(p):
        value=value*x+c
    return value


def near_sign(p,x,direction):
    sign=1
    while p:
        v=val(p,x)*sign
        if v:
            return 1 if v>0 else -1
        sign*=direction
        p=derivative(p)
    return 0


def open_roots(p,a,b):
    # Square-free polynomial; use one-sided limits, so endpoints are excluded.
    if len(p)<=1:
        return 0
    chain=[p,derivative(p)]
    while chain[-1]:
        rem=polydiv(chain[-2],chain[-1])[1]
        if not rem:
            break
        chain.append([-v for v in rem])
    def variations(x,d):
        s=[near_sign(q,x,d) for q in chain]
        return sum(v!=w for v,w in zip(s,s[1:]))
    return variations(a,1)-variations(b,-1)


def nonnegative(p,a,b):
    if a==b:
        return val(p,a)>=0
    p=trim(p)
    if not p:
        return True
    if near_sign(p,a,1)<0:
        return False
    # Yun square-free decomposition. An odd-multiplicity interior root changes sign.
    g=gcd(p,derivative(p))
    w=quotient(p,g)
    i=1
    while len(w)>1:
        y=gcd(w,g)
        factor=quotient(w,y)
        if i%2 and open_roots(factor,a,b):
            return False
        w=y
        g=quotient(g,y)
        i+=1
    return True


def check(data):
    lo,hi=map(F,data["domain"])
    assert 0<=lo<hi<=1
    bands={int(k):(F(a),F(b)) for k,a,b in data["bands"]}
    assert len(bands)==len(data["bands"]) and all(k>0 and a<=b for k,(a,b) in bands.items())
    targets=[tuple(map(F,pair)) for pair in data["targets"]]
    assert all(lo<=a<=b<=hi for a,b in targets)
    cert=data["certificate"]
    law=[tuple(map(F,pair)) for pair in cert["law"]]
    p=list(map(F,cert["q"]))
    assert p and all(c==0 or i in bands or i==0 for i,c in enumerate(p))
    assert all(lo<=x<=hi and w>=0 for x,w in law) and sum(w for x,w in law)==1
    raw={k:sum(w*x**k for x,w in law) for k in bands}
    assert all(a<=raw[k]<=b for k,(a,b) in bands.items())
    lower=sum(w for x,w in law if any(a<=x<=b for a,b in targets))
    assert nonnegative(p,lo,hi)
    shifted=[p[0]-1,*p[1:]]
    assert all(nonnegative(shifted,a,b) for a,b in targets)
    upper=p[0]+sum(c*(bands[i][1] if c>0 else bands[i][0])
                   for i,c in enumerate(p) if i>0 and c)
    assert lower<=upper
    return {"lower":str(lower),"upper":str(upper),"exact":lower==upper,
            "raw_readings":{str(k):str(v) for k,v in raw.items()},
            "active_upper":[i for i,c in enumerate(p) if i and c>0],
            "active_lower":[i for i,c in enumerate(p) if i and c<0]}


if __name__=="__main__":
    for s in sys.argv[1:]:
        print(json.dumps(check(json.loads(Path(s).read_text(encoding="utf-8"))),indent=2))

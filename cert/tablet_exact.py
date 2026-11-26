"""Closed-form two-tail solution on Shah's four mean readings; certified intervals."""
import json
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
if not __debug__:
    raise RuntimeError("Run certificate checks with Python assertions enabled.")
from check_certificate import I, UNIT, channel, floorq, parse
here=Path(__file__).resolve().parent

def power(x,k):
    y=I(1)
    for _ in range(k):
        y=y*x
    return y

def root(x):
    assert x.lo>0
    a=isqrt(floorq(x.lo*UNIT**2))
    b=isqrt(floorq(x.hi*UNIT**2))+1
    return I(F(a,UNIT),F(b,UNIT))

def out(x):
    return {"lower":str(x.lo),"upper":str(x.hi),"midpoint":float((x.lo+x.hi)/2)}

def main():
    t,L,U,target=parse(json.loads((here/"tablet.json").read_text()))
    a=channel(t[0],target[0][1])
    b=channel(t[0],target[1][0])
    m=I(L[0])
    v=I(U[2])
    delta=(v-power(m,3))/(a-m)
    center=(root(power(a+I(2)*m,2)-I(4)*delta)-a)/I(2)
    p=(m-center)/(a-center)
    def gap(x):
        return power(x-center,2)*(x+I(2)*center)
    fast_ratio=gap(b)/gap(a)
    assert b.hi<center.lo<m.hi<a.lo and 0<p.lo<p.hi<1 and fast_ratio.lo>1
    rows=[p*power(a,j)+(I(1)-p)*power(center,j) for j in (1,2,3,6)]
    for i in [1,3]:
        assert L[i]<rows[i].lo<=rows[i].hi<U[i]
    result=dict(mass=out(p),center_coordinate=out(center),fast_certificate=out(fast_ratio),
                remaining_witness_moments=[out(rows[1]),out(rows[3])])
    (here/"tablet-exact.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf8")
    print(json.dumps(result,indent=2))
if __name__=="__main__":
    main()

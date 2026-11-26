"""Check a kinetic mass certificate with the Python standard library only.

Inputs are decimal strings, rational strings or positive times sqrt(rational).
A support-basis witness denotes the exact solution of the stated reading
equalities and normalization. Fraction intervals certify its existence, sign
and remaining inequalities. No optimizer is used by this verifier.
"""
import argparse
from decimal import Decimal, localcontext
from fractions import Fraction as F
import json
from math import isqrt
from pathlib import Path

UNIT = 10**48

def floorq(x):
    return x.numerator // x.denominator

def round_down(x):
    return F(floorq(x * UNIT), UNIT)

def round_up(x):
    return -round_down(-x)

class I:
    def __init__(self, lo, hi=None):
        self.lo = F(lo)
        self.hi = self.lo if hi is None else F(hi)
        if self.lo > self.hi:
            raise ValueError("reversed interval")
    def __add__(self, y):
        return I(round_down(self.lo+y.lo), round_up(self.hi+y.hi))
    def __sub__(self, y):
        return I(round_down(self.lo-y.hi), round_up(self.hi-y.lo))
    def __mul__(self, y):
        vals = [a*b for a in (self.lo,self.hi) for b in (y.lo,y.hi)]
        return I(round_down(min(vals)), round_up(max(vals)))
    def __truediv__(self, y):
        if y.lo <= 0 <= y.hi:
            raise ArithmeticError("pivot interval contains zero")
        return self * I(1/y.hi,1/y.lo)

def time_value(s):
    s = str(s)
    if s.startswith("sqrt(") and s.endswith(")"):
        q = F(s[5:-1])
        if q <= 0:
            raise ValueError("times must be positive")
        n = isqrt(floorq(q*UNIT**2))
        t = I(F(n,UNIT), F(n+1,UNIT))
    else:
        t = I(F(s))
    if t.lo <= 0:
        raise ValueError("positive time required")
    return t

def expminus(x):
    """Enclose exp(-x) using Decimal's correctly rounded exp and outward guards."""
    if x < 0:
        raise ValueError("negative exponential argument")
    if x == 0:
        return I(1)
    if x >= 400:
        return I(0,F(1,UNIT))  # exp(-400) < 2^-400 < 10^-48
    a, b = floorq(x*UNIT), -floorq(-x*UNIT)
    with localcontext() as ctx:
        ctx.prec = 80
        l = (-Decimal(b).scaleb(-48)).exp().next_minus()
        h = (-Decimal(a).scaleb(-48)).exp().next_plus()
        return I(max(0,round_down(F(l))), min(1,round_up(F(h))))

def channel(t,k):
    return I(expminus(t.hi*k).lo,expminus(t.lo*k).hi)

def dot(x,y):
    return sum((a*b for a,b in zip(x,y)),I(0))

def solve_basis(matrix, rhs):
    rows = [list(r)+[v] for r,v in zip(matrix,rhs)]
    n=len(rows)
    for j in range(n):
        pivot=max(range(j,n),key=lambda i:max(rows[i][j].lo,-rows[i][j].hi))
        rows[j],rows[pivot]=rows[pivot],rows[j]
        divisor=rows[j][j]
        rows[j]=[v/divisor for v in rows[j]]
        for i in range(n):
            if i != j:
                c=rows[i][j]
                rows[i]=[a-c*b for a,b in zip(rows[i],rows[j])]
    return [r[-1] for r in rows]

def parse(data):
    supplied_times=data["times"]
    if "lower" in data or "upper" in data:
        L=list(map(F,data["lower"]))
        U=list(map(F,data["upper"]))
    else:
        values=list(map(F,data["values"]))
        errors=data["errors"]
        if len(values)!=len(errors):
            raise ValueError("one error specification per value is required")
        L,U=[],[]
        for value,error in zip(values,errors):
            minus,plus=map(F,error) if isinstance(error,list) else (F(error),F(error))
            if min(minus,plus)<0:
                raise ValueError("error widths must be nonnegative")
            L.append(value-minus)
            U.append(value+plus)
    if len(supplied_times)!=len(L) or len(L)!=len(U):
        raise ValueError("one band per time is required")
    if any(l>u for l,u in zip(L,U)):
        raise ValueError("input box is empty")
    # Nonnegative times are equal exactly when their rational squares agree.
    # Preserve first-occurrence order so all witness indices are reproducible.
    readings={}
    for value,l,u in zip(supplied_times,L,U):
        raw=str(value)
        if raw.startswith("sqrt(") and raw.endswith(")"):
            square=F(raw[5:-1])
            if square<0:
                raise ValueError("negative square-root radicand")
        else:
            t=F(raw)
            if t<0:
                raise ValueError("negative measurement time")
            square=t*t
        if square==0:
            if not l<=1<=u:
                raise ValueError("infeasible: a zero-time band excludes normalization 1")
            continue
        if square in readings:
            old_time,old_l,old_u=readings[square]
            l,u=max(l,old_l),min(u,old_u)
            if l>u:
                raise ValueError("infeasible: repeated-time bands have empty intersection")
            readings[square]=old_time,l,u
        else:
            qt=exact_time(value)
            readings[square]=(I(qt) if qt is not None else time_value(value)),l,u
    times=[record[0] for record in readings.values()]
    L=[record[1] for record in readings.values()]
    U=[record[2] for record in readings.values()]
    target=[(F(l), None if u is None else F(u)) for l,u in data["target"]]
    if any(l<0 or (u is not None and u<l) for l,u in target):
        raise ValueError("invalid target interval")
    return times,L,U,target

def table(data,knots):
    times,L,U,target=parse(data)
    if not times:
        raise ValueError("use a normalization_only certificate for zero positive times")
    G=list(map(F,knots))
    if sorted(set(G))!=G or not G or G[0]!=0:
        raise ValueError("grid must start at zero and be strictly increasing")
    if any(x not in G for interval in target for x in interval if x is not None):
        raise ValueError("a target endpoint is missing")
    hit=[int(any(l<=k and (u is None or k<=u) for l,u in target)) for k in G]
    half=[[channel(t,k/2) for k in G] for t in times]
    cols=[[v*v for v in row] for row in half]
    # Clamp exact range to [0,1] after outward interval multiplication.
    cols=[[I(max(0,c.lo),min(1,c.hi)) for c in row] for row in cols]
    ds=[max([c[-1].hi]+[(a.hi-b.lo)**2 for a,b in zip(h,h[1:])])
        for h,c in zip(half,cols)]
    return L,U,hit,cols,ds

def exact_time(value):
    """Rational value of a time, when available without approximation."""
    text = str(value)
    if not text.startswith("sqrt("):
        return F(text)
    radicand = F(text[5:-1])
    a, b = isqrt(radicand.numerator), isqrt(radicand.denominator)
    return F(a,b) if a*a == radicand.numerator and b*b == radicand.denominator else None

def determinate_pairs(times, L, U):
    """A zero variance identity forces one compactified rate."""
    qt = [t.lo if t.lo==t.hi else None for t in times]
    slots = {}
    for i,t in enumerate(qt):
        if t is not None and L[i] == U[i]:
            slots.setdefault(t,[]).append(i)
    for t,first in slots.items():
        for i in first:
            for j in slots.get(2*t,[]):
                if L[j] == L[i]**2:
                    yield i,j

def rate_interval(m,t):
    if m == 1:
        return I(0)
    with localcontext() as ctx:
        ctx.prec = 80
        v = Decimal(m.numerator)/Decimal(m.denominator)
        lo, hi = v.next_minus(), v.next_plus()
        if lo <= 0 or not hi.is_finite():
            raise ArithmeticError("could not enclose the positive mean")
        left = -F(hi.ln().next_plus())/t
        right = -F(lo.ln().next_minus())/t
        return I(max(F(0),left),right)

def verify_determinate(data, pair):
    times,L,U,target = parse(data)
    if len(pair) != 2 or tuple(pair) not in determinate_pairs(times,L,U):
        raise ValueError("pair does not certify zero variance")
    i,j = pair
    t,m = times[i].lo,L[i]
    if m <= 0 or m > 1:
        return {"status":"infeasible","reason":"a finite rate has positive survival at most one"}
    rate = rate_interval(m,t)
    unresolved = False
    for h,time in enumerate(times):
        exact = time.lo if time.lo==time.hi else None
        ratio = exact/t if exact is not None else None
        if m == 1:
            inside = L[h] <= 1 <= U[h]
        elif ratio is not None and max(ratio.numerator,ratio.denominator) <= 512:
            # Positive powers preserve order. This also verifies exact bands.
            a,b = ratio.numerator,ratio.denominator
            moment_power = m**a
            inside = (L[h] <= 0 or L[h]**b <= moment_power) and (
                      U[h] > 0 and moment_power <= U[h]**b)
        else:
            yrange = I(channel(time,rate.hi).lo,channel(time,rate.lo).hi)
            if yrange.hi < L[h] or yrange.lo > U[h]:
                inside = False
            elif L[h] <= yrange.lo and yrange.hi <= U[h]:
                inside = True
            else:
                unresolved = True
                continue
        if not inside:
            return {"status":"infeasible","reason":"forced rate violates another reading","row":h}
    if unresolved:
        raise ArithmeticError("forced-rate reading comparison unresolved")
    hit = any(l <= rate.lo and (u is None or rate.hi <= u) for l,u in target)
    miss = all(rate.hi < l or (u is not None and u < rate.lo) for l,u in target)
    if not hit and not miss:
        raise ArithmeticError("forced rate unresolved at a target endpoint")
    p = int(hit)
    return {"status":"certified","lower":str(p),"upper":str(p),
            "lower_decimal":float(p),"upper_decimal":float(p),"gap":0.0,
            "forced_rate":"-log("+str(m)+")/("+str(t)+")",
            "rate_enclosure":[str(rate.lo),str(rate.hi)]}

def verify(data,proof):
    if proof["kind"] == "normalization_only":
        times,L,U,target=parse(data)
        if times:
            raise ValueError("positive-time observations require another certificate")
        # A Dirac law at a target point attains one. All laws attain zero on an empty set.
        p=int(bool(target))
        rate=target[0][0] if target else F(0)
        return {"status":"certified","lower":str(p),"upper":str(p),
                "lower_decimal":float(p),"upper_decimal":float(p),"gap":0.0,
                "attained_rate":str(rate)}
    if proof["kind"] == "determinate":
        return verify_determinate(data,proof["pair"])
    if proof["kind"] not in ("separation","enclosure"):
        raise ValueError("unknown certificate kind")
    L,U,hit,cols,ds=table(data,proof["grid"])
    N=len(hit)
    beta=list(map(F,proof["coefficients"]))
    if len(beta)!=len(L):
        raise ValueError("wrong number of signed coefficients")
    at_nodes=[dot(list(map(I,beta)),[r[j] for r in cols]) for j in range(N)]
    if proof["kind"]=="separation":
        support=max(v.hi for v in at_nodes)+sum(max(-b,0)*d for b,d in zip(beta,ds))
        box_min=sum(b*(l if b>=0 else u) for b,l,u in zip(beta,L,U))
        if not box_min>support:
            raise ValueError("separation not certified")
        return {"status":"infeasible","separation_margin":str(box_min-support)}
    intercept=max(v-y.lo for v,y in zip(hit,at_nodes))
    upper=min(F(1),intercept+sum(b*(u+d if b>=0 else l) for b,l,u,d in zip(beta,L,U,ds)))
    stats={"status":"upper_bound_only","upper":str(upper),"upper_decimal":float(upper),
           "grid_nodes":N,"max_channel_error":float(max(ds))}
    wit=proof.get("witness")
    if wit is None:
        return stats
    support=wit["indices"]
    if not support or len(set(support))!=len(support) or any(not(0<=j<N) for j in support):
        raise ValueError("invalid witness support")
    constraints=wit["active"]
    if len(constraints)+1!=len(support) or len({i for i,side in constraints})!=len(constraints):
        raise ValueError("invalid number of independent equalities")
    mat=[[I(1) for _ in support]]
    rhs=[I(1)]
    for i,side in constraints:
        if i<0 or i>=len(L) or side not in ("lower","upper"):
            raise ValueError("invalid equality")
        mat.append([cols[i][j] for j in support])
        rhs.append(I(L[i] if side=="lower" else U[i]))
    weights=solve_basis(mat,rhs)
    if any(w.lo<0 for w in weights):
        raise ArithmeticError("weight sign unresolved")
    for i,row in enumerate(cols):
        if any(index==i for index,_ in constraints):
            if L[i]>U[i]:
                raise ValueError("empty input band")
            continue
        value=dot([row[j] for j in support],weights)
        if value.lo<L[i] or value.hi>U[i]:
            raise ArithmeticError("a remaining band was not certified")
    lower=max(F(0),sum(w.lo*hit[j] for j,w in zip(support,weights)))
    if lower>upper:
        raise ArithmeticError("inconsistent bounds")
    stats.update(status="certified",lower=str(lower),lower_decimal=float(lower),
                 gap=float(upper-lower),weight_enclosures=[[str(w.lo),str(w.hi)] for w in weights])
    return stats

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("file",type=Path)
    args=ap.parse_args()
    obj=json.loads(args.file.read_text(encoding="utf8"),parse_float=str)
    print(json.dumps(verify(obj["input"],obj["proof"]),indent=2))

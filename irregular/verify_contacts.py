"""Directed decimal enclosures and separate primal checks for the interval-contact theorem."""
from decimal import Context, Decimal as D, ROUND_CEILING, ROUND_FLOOR, ROUND_HALF_EVEN
from fractions import Fraction as F
from pathlib import Path
import json
import numpy as np
from scipy.optimize import linprog

# Decimal's ln, exp and sqrt are correctly rounded to nearest. Move out by one ulp.
L = Context(prec=60, rounding=ROUND_FLOOR)
U = Context(prec=60, rounding=ROUND_CEILING)
N = Context(prec=60, rounding=ROUND_HALF_EVEN)


class Interval:
    def __init__(self, a, b=None):
        self.lo = D(a)
        self.hi = D(a if b is None else b)

    def __add__(self, other):
        return Interval(L.add(self.lo, other.lo), U.add(self.hi, other.hi))

    def __sub__(self, other):
        return Interval(L.subtract(self.lo, other.hi), U.subtract(self.hi, other.lo))

    def __mul__(self, other):
        pairs = [(x, y) for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return Interval(min(L.multiply(x,y) for x,y in pairs),
                        max(U.multiply(x,y) for x,y in pairs))

    def __truediv__(self, other):
        assert other.lo > 0
        return self * Interval(L.divide(1,other.hi), U.divide(1,other.lo))

    def increasing(self, fn):
        return Interval(N.next_minus(fn(self.lo)), N.next_plus(fn(self.hi)))

    def power(self, exponent):
        assert self.lo > 0
        return (exponent * self.increasing(N.ln)).increasing(N.exp)

    def endpoints(self):
        return list(map(str, (self.lo, self.hi)))


def irrational_two_tail():
    a,b,one=Interval(".25"),Interval(".75"),Interval(1)
    rho=Interval(2).increasing(N.sqrt)
    m=(b.power(rho)-a.power(rho))/(b-a)
    c=(m/rho).power(one/(rho-one))
    gap=a.power(rho)-c.power(rho)-m*(a-c)
    p=(Interval(".39")-c.power(rho)-m*(Interval(".50")-c))/gap
    wb=(Interval(".50")-c-p*(a-c))/(b-a)
    wa,wc=p-wb,one-p
    assert min(w.lo for w in (wa,wb,wc))>0
    assert p.hi-p.lo<D("1e-55")
    grids=[]
    for count in (201,801,3201,12801):
        x=np.linspace(0,1,count)
        # Independent mesh excludes the analytic central atom.
        A=np.vstack((x,x**np.sqrt(2)))
        obj=((x<=.25)|(x>=.75)).astype(float)
        res=linprog(-obj, A_ub=np.vstack((A,-A)), b_ub=(.51,.39,-.50,-.38),
                    A_eq=np.ones((1,len(x))), b_eq=[1], bounds=(0,None),
                    method="highs",options={"primal_feasibility_tolerance":1e-10,
                                          "dual_feasibility_tolerance":1e-10})
        assert res.success and abs(sum(res.x)-1)<1e-9
        value=float(-res.fun)
        assert value<float(p.hi)+1e-8
        grids.append({"points":count, "primal":value, "limit_minus_grid":float(p.lo)-value})
    assert abs(grids[-1]["limit_minus_grid"])<2e-8
    return {"central_survival":c.endpoints(),"m":m.endpoints(),"mass":p.endpoints(),
            "weights":[w.endpoints() for w in (wa,wc,wb)],"grid_checks":grids}


def poly_mul(f,g):
    h=[F(0) for _ in range(len(f)+len(g)-1)]
    for i,a in enumerate(f):
        for j,b in enumerate(g):
            h[i+j]+=a*b
    return h


def five_node():
    # Physical interval x in [1/5,1]. y=(5x-3)/2 maps it to [-1,1].
    # Q=1+(1/4-y^2)*y^2/(3/4).
    Y=[F(-3,2),F(5,2)]
    Y2=poly_mul(Y,Y)
    neg=[-c for c in Y2]
    neg[0]+=F(1,4)
    Q=[c/F(3,4) for c in poly_mul(Y2,neg)]
    Q[0]+=1
    x=[F(i,5) for i in range(1,6)]
    m=[sum(u**j for u in x)/5 for j in range(5)]
    endpoint=[sum(q*u**j for j,q in enumerate(Q)) for u in x]
    assert endpoint==[0,1,1,1,0]
    for q in Q[1:]: assert q!=0
    assert sum(a*b for a,b in zip(Q,m))==F(3,5)
    # Uniqueness of the five positive weights follows from this exact Vandermonde.
    det=F(1)
    for i,u in enumerate(x):
        for v in x[:i]: det*=u-v
    assert det>0
    bounds=[(str(v-F(1,1000)),str(v)) if q>0 else (str(v),str(v+F(1,1000)))
            for q,v in zip(Q[1:],m[1:])]
    return {"rates_coordinate":list(map(str,x)),"dual_coefficients":list(map(str,Q)),
            "contacts":list(map(str,endpoint)),"positive_width_bands":bounds,
            "vandermonde":str(det),"unique_weights":["1/5"]*5,"mass":"3/5"}


if __name__=="__main__":
    data={"irrational_two_tail":irrational_two_tail(),"four_times_one_interval":five_node()}
    Path(__file__).with_name("contact-results.json").write_text(json.dumps(data,indent=2)+"\n")
    print("max two-tail mass",data["irrational_two_tail"]["mass"])
    print("four-time unique support size",len(data["four_times_one_interval"]["unique_weights"]))

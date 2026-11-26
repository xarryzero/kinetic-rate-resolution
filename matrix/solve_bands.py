"""Certified radius brackets for rational commensurate reading boxes and target unions.

Usage: python solve_bands.py example_union.json --bits 12
Requires z3-solver (tested with 5.4.1). All JSON numbers must be integers or
rational strings. An UNSAT upper test uses exact real polynomial arithmetic.
"""
from itertools import combinations
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import argparse
import json
import z3


def rat(x):
    if isinstance(x, bool) or not isinstance(x, (str, int)):
        raise ValueError("Use an integer or quoted rational for each bound.")
    return Fraction(x)


def R(x):
    f = Fraction(x)
    return z3.Q(f.numerator, f.denominator)


def require_psd(solver, matrix):
    # Every principal minor, including nonleading and singular cases.
    @lru_cache(maxsize=None)
    def det(rows, cols):
        if len(rows) == 1:
            return matrix[rows[0]][cols[0]]
        return z3.Sum([(-1)**i * matrix[rows[0]][j] *
                       det(rows[1:], cols[:i]+cols[i+1:])
                       for i, j in enumerate(cols)])
    for size in range(1, len(matrix)+1):
        for subset in combinations(range(len(matrix)), size):
            solver.add(det(subset,subset) >= 0)


def parcel(solver, name, degree, lo, hi):
    mass = z3.Real(name+"_0")
    solver.add(mass >= 0)
    if lo == hi:
        return [mass * R(lo**j) for j in range(degree+1)]
    moments = [mass] + [z3.Real(name+"_"+str(j)) for j in range(1, degree+1)]
    if degree % 2 == 0:
        specs = [(degree//2, [1]), (degree//2-1, [-lo*hi,lo+hi,-1])]
    else:
        specs = [(degree//2,[-lo,1]), (degree//2,[hi,-1])]
    for size, polynomial in specs:
        if size < 0:
            continue
        def entry(j):
            return z3.Sum([R(coef)*moments[j+k] for k,coef in enumerate(polynomial)])
        require_psd(solver, [[entry(i+j) for j in range(size+1)]
                             for i in range(size+1)])
    return moments


def solve(data, bits=12, timeout_ms=30000, witness=False):
    lo,hi = map(rat,data["domain"])
    if not 0 <= lo < hi <= 1:
        raise ValueError("Expected compact survival domain in [0,1].")
    rows = [(int(k),rat(a),rat(b)) for k,a,b in data["bands"]]
    if (any(not isinstance(k,int) or isinstance(k,bool) for k,_,_ in data["bands"])
            or any(k<=0 or a>b for k,a,b in rows)):
        raise ValueError("Require positive integer powers and ordered bounds.")
    targets = [tuple(map(rat,p)) for p in data["targets"]]
    if any(not lo<=a<=b<=hi for a,b in targets):
        raise ValueError("Target intervals must lie inside the domain.")
    if not rows:
        value = "1" if targets else "0"
        report = dict(status="certified", lower=value, upper=value, degree=0,
                      measurements=0, solver=z3.get_version_string())
        if witness:
            report["witness"] = [{"coordinate": R(targets[0][0] if targets else lo).sexpr(),
                                  "weight": "1.0"}]
        return report
    N=max(k for k,_,_ in rows)
    solver=z3.SolverFor("QF_NRA")
    solver.set(timeout=timeout_ms)
    target_parts=[parcel(solver,"T"+str(i),N,a,b) for i,(a,b) in enumerate(targets)]
    residual=parcel(solver,"R",N,lo,hi)
    total=[residual[j] + z3.Sum([p[j] for p in target_parts]) for j in range(N+1)]
    solver.add(total[0]==1)
    for k,a,b in rows:
        solver.add(total[k]>=R(a),total[k]<=R(b))
    mass=z3.Sum([p[0] for p in target_parts]) if target_parts else R(0)

    def query(extra):
        solver.push()
        solver.add(extra)
        outcome=solver.check()
        if outcome==z3.unknown:
            why=solver.reason_unknown()
            solver.pop()
            raise RuntimeError("Unresolved decision: "+why)
        solver.pop()
        return outcome==z3.sat

    if not query(z3.BoolVal(True)):
        return {"status":"infeasible"}
    # At degree at most two the equivalent majorant uses only three unknowns.
    # Test its endpoint minima and, for a convex quadratic, its interior vertex.
    def quadratic_dual(value, strict):
        c=[z3.Real(f"c{i}") for i in range(3)]
        active={k:(a,b) for k,a,b in rows}
        if len(active)!=len(rows):
            return None
        dual=z3.SolverFor("QF_NRA")
        dual.set(timeout=timeout_ms)
        for k in (1,2):
            if k not in active:
                dual.add(c[k]==0)
        obj=c[0]+z3.Sum([z3.If(c[k]>=0,R(b)*c[k],R(a)*c[k]) for k,(a,b) in active.items()])
        dual.add(obj < R(value) if strict else obj <= R(value))
        for a,b,level in [(lo,hi,0)]+[(a,b,1) for a,b in targets]:
            def poly(t):
                return c[0]-level+c[1]*R(t)+c[2]*R(t*t)
            dual.add(poly(a)>=0,poly(b)>=0)
            dual.add(z3.Implies(z3.And(c[2]>0,c[1]+2*c[2]*R(a)<0,c[1]+2*c[2]*R(b)>0),
                                4*c[2]*(c[0]-level)>=c[1]*c[1]))
        result=dual.check()
        return None if result==z3.unknown else result==z3.sat

    def can_reach(value):
        if N<=2:
            below=quadratic_dual(value,True)
            if below is not None:
                return not below
        return query(mass>=R(value))

    lower,upper=Fraction(0),Fraction(1)
    for _ in range(bits):
        mid=(lower+upper)/2
        if can_reach(mid):
            lower=mid
        else:
            upper=mid
    # Certify exact dyadic endpoints if they happen to be attained maxima.
    simple=((lower+upper)/2).limit_denominator(max(2,2**(bits//2)))
    for x in dict.fromkeys(v for v in (simple,lower,upper) if lower<=v<=upper):
        above=quadratic_dual(x,False) if N<=2 else None
        if above is True and can_reach(x):
            lower=upper=x
            break
        if above is None and query(mass==R(x)) and not query(mass>R(x)):
            lower=upper=x
            break
    report=dict(status="certified",lower=str(lower),upper=str(upper),
                degree=N,measurements=len(rows),solver=z3.get_version_string())
    if witness:
        # A finite rational grid is used only to propose a lower witness.
        # Its exact feasibility never certifies an upper bound.
        ends=sorted({lo,hi,*[t for interval in targets for t in interval]})
        grid=sorted(set(ends+[(a+b)/2 for a,b in zip(ends,ends[1:])]))
        grid_w=[z3.Real(f"gw{i}") for i in range(len(grid))]
        fixed=z3.SolverFor("QF_LRA")
        fixed.add(z3.Sum(grid_w)==1,*[v>=0 for v in grid_w])
        for k,a,b in rows:
            reading=z3.Sum([v*R(t**k) for v,t in zip(grid_w,grid)])
            fixed.add(reading>=R(a),reading<=R(b))
        fixed.add(z3.Sum([v for v,t in zip(grid_w,grid) if any(a<=t<=b for a,b in targets)])>=R(lower))
        if fixed.check()==z3.sat:
            model=fixed.model()
            report["witness"]=[{"coordinate":R(t).sexpr(),"weight":model.eval(v).sexpr()}
                               for v,t in zip(grid_w,grid) if not z3.is_true(model.eval(v==0))]
            return report
        # Richter finite cubature for 1, all measured powers, and the indicator.
        # For a singleton target the sharp support bound supplies a smaller model.
        n=len({k for k,_,_ in rows})
        count=n//2+2 if len(targets)==1 and targets[0][0]==targets[0][1] else n+2
        w=[z3.Real(f"w_{i}") for i in range(count)]
        x=[z3.Real(f"x_{i}") for i in range(count)]
        direct=z3.SolverFor("QF_NRA")
        direct.set(timeout=timeout_ms)
        direct.add(z3.Sum(w)==1)
        for i,(v,t) in enumerate(zip(w,x)):
            direct.add(v>=0,t>=R(lo),t<=R(hi))
            if i:
                direct.add(x[i-1]<=t)
        for k,a,b in rows:
            reading=z3.Sum([v*t**k for v,t in zip(w,x)])
            direct.add(reading>=R(a),reading<=R(b))
        parts=[z3.If(z3.Or([z3.And(t>=R(a),t<=R(b)) for a,b in targets]),v,R(0))
               for v,t in zip(w,x)]
        direct.add(z3.Sum(parts)>=R(lower))
        status=direct.check()
        if status==z3.sat:
            model=direct.model()
            report["witness"]=[{"coordinate":model.eval(t).sexpr(),"weight":model.eval(v).sexpr()}
                               for v,t in zip(w,x) if not z3.is_true(model.eval(v==0))]
        elif status==z3.unknown:
            report["witness_pending"]=direct.reason_unknown()
        else:
            raise ArithmeticError("Atomic cross-check contradicts moment feasibility.")
    return report


if __name__=="__main__":
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument("input",type=Path)
    arg.add_argument("--bits",type=int,default=12)
    arg.add_argument("--timeout-ms",type=int,default=30000)
    arg.add_argument("--witness",action="store_true",help="recover an algebraic lower-bound law")
    opts=arg.parse_args()
    if opts.bits<1 or opts.timeout_ms<1:
        arg.error("Use positive precision and timeout.")
    print(json.dumps(solve(json.loads(opts.input.read_text(encoding="utf-8")),
                           opts.bits,opts.timeout_ms,opts.witness),indent=2))

"""Enclose the maximum mass of a union of physical rate intervals.

Run python resolve.py input.json --mesh 32 --output proof.json.
Only the proposal stage uses NumPy/SciPy; check_certificate.py verifies
the saved witness and continuum upper bound without a numerical solver.
"""
import argparse
from itertools import combinations
import json
from math import log
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from check_certificate import F, determinate_pairs, parse, table, verify

def make_grid(times,target,N):
    if N<2:
        raise ValueError("mesh must be at least two")
    grid={F(0)}
    for t in times:
        approx=float((t.lo+t.hi)/2)
        for j in range(1,N):
            grid.add(F(format(-2*log(j/N)/approx,".16g")))
    grid.update(v for pair in target for v in pair if v is not None)
    return [str(v) for v in sorted(grid)]

def propose(data,N):
    times,L,U,target=parse(data)
    if any(l>u for l,u in zip(L,U)):
        raise ValueError("input box is empty")
    if not times:
        proof={"kind":"normalization_only"}
        return proof,verify(data,proof)
    for pair in determinate_pairs(times,L,U):
        proof={"kind":"determinate","pair":list(pair)}
        try:
            return proof,verify(data,proof)
        except ArithmeticError:
            continue
    grid=make_grid(times,target,N)
    L,U,hit,cols,ds=table(data,grid)
    C=np.array([[float((v.lo+v.hi)/2) for v in row] for row in cols])
    low=np.array(L,dtype=float)
    high=np.array(U,dtype=float)
    step=np.array(ds,dtype=float)
    n,Ngrid=C.shape
    def solve(widths):
        return linprog(-np.array(hit),A_ub=np.vstack([C,-C]),
                       b_ub=np.r_[widths,-low], A_eq=np.ones((1,Ngrid)),b_eq=[1],
                       bounds=(0,None),method="highs",
                       options={"primal_feasibility_tolerance":1.e-10,
                                "dual_feasibility_tolerance":1.e-10})
    outer=solve(high+step)
    if not outer.success:
        # Normalize the separating multipliers in their positive/negative split.
        # c >= beta.F(g); subtract rounding allowance on negative beta.
        D=np.column_stack([C.T,-C.T,-np.ones(Ngrid)])
        A=np.vstack([D,np.r_[np.ones(2*n),0.]])
        sep=linprog(np.r_[-low,high+step,1.],A_ub=A,b_ub=np.r_[np.zeros(Ngrid),1.],
                    bounds=[(0,None)]*(2*n)+[(None,None)],method="highs")
        if not sep.success:
            raise ArithmeticError("no certified status from this grid")
        beta=sep.x[:n]-sep.x[n:2*n]
        proof={"kind":"separation","grid":grid,"coefficients":[format(v,".16g") for v in beta]}
        return proof,verify(data,proof)
    lam=outer.ineqlin.marginals
    beta=-lam[:n]+lam[n:]
    proof={"kind":"enclosure","grid":grid,"coefficients":[format(v,".16g") for v in beta]}
    inner=solve(high)
    if inner.success:
        support=np.flatnonzero(inner.x>1.e-10).tolist()
        y=C@inner.x
        choices=[]
        for j in range(n):
            for side,b in (("lower",low[j]),("upper",high[j])):
                choices.append((abs(y[j]-b),j,side))
        # Degeneracy can offer more tight rows than independent conditions.
        choices=[(j,s) for gap,j,s in sorted(choices) if gap<=1.e-7]
        for active in combinations(choices,len(support)-1):
            if len({j for j,s in active})!=len(active):
                continue
            proof["witness"]={"indices":support,"active":list(active)}
            try:
                return proof,verify(data,proof)
            except ArithmeticError:
                pass
        proof.pop("witness",None)
    return proof,verify(data,proof)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file",type=Path)
    parser.add_argument("--mesh",type=int,default=32)
    parser.add_argument("--output",type=Path,required=True)
    args=parser.parse_args()
    data=json.loads(args.file.read_text(encoding="utf8"),parse_float=str)
    proof,result=propose(data,args.mesh)
    args.output.write_text(json.dumps({"input":data,"proof":proof,"verified":result},indent=2)+"\n",
                           encoding="utf8")
    print(result["status"],result.get("lower_decimal"),result.get("upper_decimal"))

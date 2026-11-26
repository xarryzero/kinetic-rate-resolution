"""Finite-width checks of the normalized formula with a vanishing reference weight."""
from fractions import Fraction as F
from pathlib import Path
import json
from check_nested import solve, positive_definite, dot, kernel_mass

def sample(h):
    nodes=[F(1,2),1/(2*(1+h)**2)]
    z=1/(2*(1+h)); w=[h,1-h]
    eta=h**5/20; S=1/(4*h*(1-h))
    m=[sum(wi*x**j for x,wi in zip(nodes,w)) + ((-1)**j*eta if j else 0)
       for j in range(5)]
    G=[[m[i+j] for j in range(3)] for i in range(3)]
    assert positive_definite(G)
    v=[1,z,z*z]; q=solve(G,v); R=1/dot(v,q)
    assert R==kernel_mass(nodes,w,z,eta)
    r=[mj-R*z**j for j,mj in enumerate(m)]
    assert positive_definite([[r[i+j+1]-r[i+j+2] for j in range(2)] for i in range(2)])
    assert all((-1)**i*q[i]*q[0]>0 for i in range(3))
    return dict(h=str(h),eta=str(eta),S=str(S),scaled_mass=float(S*R),
        mass_over_h=float(R/h),exact_mass=str(R))

if __name__=="__main__":
    rows=[sample(F(1,n)) for n in [8,16,32,64,128,256,512,1024,2048]]
    print([(r["h"],r["scaled_mass"],r["mass_over_h"]) for r in rows])
    Path(__file__).with_name("vanishing_results.json").write_text(json.dumps(rows,indent=2)+"\n")

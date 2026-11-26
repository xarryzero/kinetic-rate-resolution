"""Observed-data perturbations, grid sensitivity, and benchmark execution times."""
import json,time,platform
from fractions import Fraction as F
from statistics import median
import numpy as np
from benchmark import HERE,envelope,fits
from certificate import check

out=[]
for sign in (-1,0,1):
    jitter=[sign*F(q) for q in ['0.35','-0.5','0.25','-0.2']]
    case=envelope(F('.2'),F('.25'),F('.002'),[1,2,3,4],jitter)
    timings=[]
    for _ in range(5):
        then=time.perf_counter(); check(case); timings.append(time.perf_counter()-then)
    for n in (100,200,400):
        f=fits([float(F(y)) for y in case['readings']],.002,case['times'],n)
        out.append(dict(sign=sign,bins=n,lower=float(F(case['lower'])),upper=float(F(case['upper'])),
                        median_check_seconds=median(timings),fits={k:{field:v[field] for field in
                        ('window_fraction','max_residual','seconds','support')} for k,v in f.items()}))
solve_times=[]
for _ in range(5):
    then=time.perf_counter()
    case=envelope(F('.2'),F('.25'),F('.002'),[1,2,3,4],[F(q) for q in ['0.35','-0.5','0.25','-0.2']])
    solve_times.append(time.perf_counter()-then)
(HERE/'sensitivity.json').write_text(json.dumps(dict(python=platform.python_version(),numpy=np.__version__,
    median_proposal_and_proof_seconds=median(solve_times),rows=out),indent=2)+'\n')
for r in out:
    print(r['sign'],r['bins'],*(round(v['window_fraction'],4) for v in r['fits'].values()),round(r['upper'],4))
print('Median certified solve time',median(solve_times))

"""Check the worked physical-rate scale and NMR table, including rounding."""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import json

root = Path(__file__).resolve().parents[1]
a, h = F(1,2), F(1,10)
g1, g2 = a, a*a
C = 2*(1/(g1*1)+1/(g2*2))
omega, d2 = 1, h*h
eta = d2/C
assert (omega,d2,C,eta)==(1,F(1,100),8,F(1,800))
assert eta/(d2/C)==1
# Alternating Taylor enclosure of exp(-h).  Exact extremizer has two atoms;
# support lies in (0,1), and the quadratic majorant uses the lower first
# moment and upper second moment throughout the original rectangle.
def trunc(n):
    return sum((-h)**j/factorial(j) for j in range(n+1))
zlo, zhi = a*trunc(15), a*trunc(14)
mean, second = a-eta,a*a+eta
var=second-mean**2
assert 0<zlo<zhi<mean<1
mass_lo=var/(var+(mean-zlo)**2)
mass_hi=var/(var+(mean-zhi)**2)
assert mean+var/(mean-zhi)<1
assert F(53,100)<mass_lo<mass_hi<F(55,100)
print("Worked example: omega=1, d^2=1/100, C=8, eta*=1/800; finite mass =",float(mass_lo),float(mass_hi))
rows=json.loads((root/'applications/transition8/nmr-control.json').read_text())
row=next(r for r in rows if F(r['scale'])==1 and F(r['anchor'])==F(69,100))
true=F(row['mass'])
lo,hi=map(F,[row['rate_xi_lower'],row['rate_xi_upper']])
raw=(lo/(1+lo),hi/(1+hi))
lead=F(row['survival_leading']); correction=F(row['correction'])
def displayed(interval, center):
    v=F(center); radius=F(1,2000)
    return all(v-radius < 100*x < v+radius for x in interval)
for name,bounds,wanted,err in [
    ('Certified', (true,true),'73.825','0.000'),
    ('Physical leading',raw,'82.375','8.550'),
    ('Survival leading',(lead,lead),'80.227','6.403'),
    ('Survival signed',(lead+correction,)*2,'74.077','0.252')]:
    assert displayed(bounds,wanted)
    assert displayed(tuple(abs(x-true) for x in bounds),err)
    print(name,wanted,err)

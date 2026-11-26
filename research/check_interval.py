"""Independent rational and polynomial checks for the four-reading window example."""
from fractions import Fraction as F

# Symmetric pairs. Entries are squared positions and total pair masses.
inner_outer=[(F(1,4),F(5,8)),(F(9,4),F(3,8))]
outside=[(F(9,16),F(240,289)),(F(22,7),F(49,289))]
for law,wanted in [(inner_outer,F(5,8)),(outside,F(0))]:
    assert all(0<=u<=4 and p>0 for u,p in law)
    assert [sum(p*u**j for u,p in law) for j in range(3)]==[1,1,F(31,16)]
    assert sum(p for u,p in law if u<=F(1,4))==wanted
# Identity follows from equality at three distinct points for quadratics.
for u in (F(-1),F(2),F(5)):
    assert (u-F(9,4))**2/4-1==(F(1,4)-u)*(F(17,4)-u)/4
    assert 1+u+F(16,15)*(u-1)**2-F(37,20)==(F(1,4)-u)*(F(13,15)-F(16,15)*u)
assert F(20,37)<F(5,8)
# Compute all moments directly in Q[sqrt(601)], independently of the recurrence.
# A tuple (a,b) denotes a+b*sqrt(601). Dividing by sqrt(601) multiplies by sqrt(601)/601.
def multiply(left, right):
    a, b = left
    c, d = right
    return a*c + 601*b*d, a*d + b*c

def sign(value):
    a,b=value
    if not b:
        return (a>0)-(a<0)
    if a>=0 and b>0: return 1
    if a<=0 and b<0: return -1
    delta=a*a-601*b*b
    return ((delta>0)-(delta<0)) * (1 if a>0 else -1)

def compare(value, boundary):
    return sign((value[0]-boundary,value[1]))

sites=[(F(1,2),F(0)),(F(5,16),F(-1,16)),(F(5,16),F(1,16))]
weights=[(F(20,37),F(0)),(F(17,74),F(245,74*601)),(F(17,74),F(-245,74*601))]
assert all(sign(w)==1 for w in weights)
assert all(compare(y,-2)==1 and compare(y,2)==-1 for y in sites)
assert compare(sites[1],F(-1,2))<0 and compare(sites[2],F(1,2))>0
terms=weights.copy()
for exponent, wanted in enumerate([F(1),F(0),F(1),F(0),F(31,16)]):
    moment=(sum(a for a,b in terms),sum(b for a,b in terms))
    assert moment==(wanted,0),(exponent,moment)
    terms=[multiply(w,y) for w,y in zip(terms,sites)]
assert weights[0][0]==F(20,37) and F(5,8)-weights[0][0]==F(25,296)
print('PASS. Central window [0, 5/8]; three atoms attain the exact single-point maximum 20/37.')
print('Verified all five ordinary moments in Q(sqrt(601)); exact difference 25/296.')

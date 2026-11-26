"""Prove a finite remainder for every 0<h<=1/32 by integer polynomial signs."""
from math import comb
from itertools import permutations
from pathlib import Path
import json

def trim(a):
    while len(a)>1 and a[-1]==0: a.pop()
    return a

def plus(a,b):
    n=max(len(a),len(b))
    return trim([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(n)])

def scale(a,k):return trim([k*v for v in a])

def times(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        if u:
            for j,v in enumerate(b):out[i+j]+=u*v
    return trim(out)

def powpoly(a,k):
    b=[1]
    for _ in range(k):b=times(a,b)
    return b

def addlist(rows):
    y=[0]
    for x in rows:y=plus(y,x)
    return y

def det(A):
    n=len(A)
    out=[0]
    for p in permutations(range(n)):
        a=[(-1)**sum(p[i]>p[j] for j in range(n) for i in range(j))]
        for i,j in enumerate(p):a=times(a,A[i][j])
        out=plus(out,a)
    return out

def minor(A,i,j):
    return [row[:j]+row[j+1:] for k,row in enumerate(A) if k!=i]

def signed(P):
    # P(h): h^m times nonzero polynomial Q. Clear positive denominators
    # in Q(t/(32*(1+t))) * (32*(1+t))^n. t ranges from 0 to infinity.
    m=next(i for i,x in enumerate(P) if x)
    P=P[m:]
    n=len(P)-1
    coeff=[sum(c*(32**(n-i))*comb(n-i,k-i) for i,c in enumerate(P[:k+1])) for k in range(n+1)]
    if min(coeff)>0:return 1
    if max(coeff)<0:return -1
    raise ValueError("inconclusive Bernstein sign",n)

def main():
    A=[1,0,1]; B=[1,1]
    def ab(i,j):return times(powpoly(A,i),powpoly(B,j))
    L=scale(ab(12,6),3*64*728)
    mon=[0]*10+[1]
    moments=[]
    for j in range(7):
        x=scale(addlist([ab(12,6),ab(12-2*j,6),ab(12,6-j)]),728*2**(6-j))
        if j: x=plus(x,scale(times(mon,ab(12,6)),(-1)**j*3*64))
        moments.append(x)
    G=[[moments[i+j] for j in range(4)] for i in range(4)]
    W=powpoly(scale(A,2),3)
    v=[powpoly(scale(A,2),3-i) for i in range(4)]
    pd=[signed(det([r[:k] for r in G[:k]])) for k in range(1,5)]
    assert pd==[1]*4
    adj=[[scale(det(minor(G,j,i)),(-1)**(i+j)) for j in range(4)] for i in range(4)]
    q=[addlist(times(c,t) for c,t in zip(row,v)) for row in adj]
    neg=[signed(scale(c,(-1)**i)) for i,c in enumerate(q)]
    pos=[signed(addlist(scale(q[j],comb(j,i)) for j in range(i,4))) for i in range(4)]
    assert len(set(neg))==len(set(pos))==1
    N=times(powpoly(W,2),det(G))
    D=times(L,addlist(times(a,b) for a,b in zip(q,v)))
    lo=plus(scale(N,5),scale(D,-2))
    hi=plus(scale(lo,-1),scale(times([0,1],D),5))
    # Positive D and inequalities for rho=N/D, uniformly including h=1/32
    # (the leading coefficient after Mobius substitution checks that endpoint).
    assert signed(D)==signed(lo)==signed(hi)==1
    result=dict(h_interval="0 < h <= 1/32",positive_leading_minors=pd,
                coeff_signs_q_of_minus_x=neg,coeff_signs_q_of_one_plus_x=pos,
                mass_lower="2/5",mass_upper="2/5+h",
                degrees=[len(x)-1 for x in [D,lo,hi]])
    print(result)
    Path(__file__).with_name("nested_remainder.json").write_text(json.dumps(result,indent=2)+"\n")
if __name__=="__main__":main()

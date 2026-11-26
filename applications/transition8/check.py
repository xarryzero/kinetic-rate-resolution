"""Independent reader for all controlled cases. Pure rational arithmetic.

Uses exact determinants, a Hankel residual and positivity of shifted moment
blocks. The proposal program instead solves by LDL^T and checks Sturm roots.
No optimizer, plotting library, or floating-point number enters this reader.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import prod, factorial,isqrt
from pathlib import Path
import csv,json,sys

HERE=Path(__file__).resolve().parent

def det(a):
    a=[list(row) for row in a]
    result=Q(1)
    for j in range(len(a)):
        k=next((i for i in range(j,len(a)) if a[i][j]),None)
        if k is None: return Q(0)
        if k!=j: a[j],a[k]=a[k],a[j]; result=-result
        pivot=a[j][j]
        result*=pivot
        for i in range(j+1,len(a)):
            ratio=a[i][j]/pivot
            for n in range(j+1,len(a)): a[i][n]-=ratio*a[j][n]
    return result

def pd(a):
    return all(det([row[:j] for row in a[:j]])>0 for j in range(1,len(a)+1))

def hankel(m,r,offset=0):
    return [[m[i+j+offset] for j in range(r)] for i in range(r)]

def mul(a,b):
    return [sum(s*t for i,s in enumerate(a) for j,t in enumerate(b) if i+j==n)
            for n in range(len(a)+len(b)-1)]

def factors(x):
    p=[Q(1)]
    for a in x: p=mul(p,[-a,Q(1)])
    return p

def kernel_witness(mx,wx,z,widths,mass):
    r=len(mx)
    m=[sum(t*b**j for t,b in zip(wx,mx))+(0 if j==0 else (-1)**j*widths[j]) for j in range(2*r+1)]
    v=[z**i for i in range(r+1)]
    assert 0<mass<1
    u=[mj-mass*z**j for j,mj in enumerate(m)]
    small=hankel(u,r)
    assert pd(small) and det(hankel(u,r+1))==0
    # A flat positive moment vector. Multiplication by X has matrix
    # small^{-1} shifted. The two PD tests force all eigenvalues into (0,1).
    shift=hankel(u,r,1)
    assert pd(shift) and pd([[a-b for a,b in zip(row1,row2)] for row1,row2 in zip(small,shift)])
    # Its monic annihilator yields the dual and the moment continuation.
    tail=u[r:2*r]
    coeff=[-det([row[:j]+[b]+row[j+1:] for row,b in zip(small,tail)])/det(small) for j in range(r)]+[Q(1)]
    center=sum(t*b for t,b in zip(coeff,v))
    assert center and all(sum(t*u[i+j] for j,t in enumerate(coeff))==0 for i in range(r+1))
    dual=[v/center**2 for v in mul(coeff,coeff)]
    value=dual[0]
    for j,c in enumerate(dual[1:],1):
        ref=sum(b*t**j for b,t in zip(wx,mx))
        value+=c*ref+abs(c)*widths[j]
    assert value==mass
    for j in range(2*r+1,max(widths)+1):
        u.append(-sum(co*u[j-r+i] for i,co in enumerate(coeff[:-1])))
        if j in widths:
            assert abs(mass*z**j+u[j]-sum(w*x**j for w,x in zip(wx,mx)))<=widths[j]
    return value

def optical_widths(budget):
    with (HERE.parent/'optical'/'gate_counts.csv').open() as f:
        row=next(r for r in list(csv.reader(f))[1:] if int(r[0])==budget and int(r[1])==1)
    counts=list(map(int,row[2:])); out=[]
    for y in counts[1:]:
        N=counts[0]+y
        u=Q(y,N)
        s=10**9
        rad=Q(isqrt((7*s*s)//(2*N))+1,s)
        p=max(Q(0),u-rad); t=min(Q(1),u+rad)
        a=p/(1-p); b=min(Q(1),t/(1-t)) if t<1 else Q(1)
        out.append((b-a)/2)
    return out

def scale(x,w,z):
    norms=[prod((z-b)/(a-b) for b in x if b!=a)**2/v for a,v in zip(x,w)]
    mass=1/sum(norms)
    return mass,mass*prod(z-a for a in x)**2,[mass*p for p in norms]

def verify_cluster(row):
    h,eta,omega,alo,ahi,xi0,xi1=[Q(row[key]) for key in ('h','eta','omega','alo','ahi','xilo','xihi')]
    name=row['design']
    r=1 if name=='sparse cubic' else 2
    shape=[Q(1)] if r==1 else ([h,1-h] if name=='weak' else [Q(1,2)]*2)
    cadence=2 if name=='wide cadence' else 1
    sites=[Q(0)] if r==1 else [Q(0),Q(2)]
    base=Q(6,7) if name=='photon-shaped' else Q(1,2)
    true=[(base/(1+h)**int(k))**cadence for k in sites];z=(base/(1+h))**cadence
    sigma=({1:Q(1),3:Q(1)} if r==1 else {cadence*j:Q(1) for j in range(1,5)})
    if name=='photon-shaped':sigma={j:v/optical_widths(100000)[0] for j,v in enumerate(optical_widths(100000)[:4],1)}
    if name=='extra gate':sigma[7]=Q(128)
    assert len(sigma)==row['n']
    dims=range(1,2*r+1)
    sums=[]
    for I in combinations(sigma,2*r):
        val=sum(sigma[j]*factorial(2*r)/(base**j*prod(abs(j-i) for i in (0,*I) if i!=j)) for j in I)
        sums.append((val,'/'.join(map(str,I))))
    C,which=min(sums)
    assert which==row['active_design']
    num,geom,_=scale(sites,shape,Q(1))
    assert num==omega and 0<xi0<=xi1
    # Independent 32-term log enclosure, contained in the reported interval.
    l=sum((-1)**(i-1)*h**i/i for i in range(1,33))
    a,b=eta*C/(geom*(l+h**33/33)**(2*r)),eta*C/(geom*l**(2*r))
    assert xi0<=a<=b<=xi1
    assert abs((a+b)/2-Q(row['target']))<Q(1,10**12)
    if r==2:
        assert alo==ahi
        kernel_witness(true,shape,z,{j//cadence:v*eta for j,v in sigma.items()},alo)
    else:
        # Recover b from the proposed mass bracket by monotone inversion.
        m=true[0]-eta; cube=true[0]**3+eta
        blo=(m-alo*z)/(1-alo); bhi=(m-ahi*z)/(1-ahi)
        assert 0<z<m<blo<=bhi<1
        def g(x):return m*z*z+(m-z)*(x*z+x*x)-cube
        assert g(blo)<=0<=g(bhi)
        # (X-b)^2(X+2b) has only a constant, linear and cubic coefficient.
        # It reaches its box supremum at m,cube, on the two support points.
        assert ahi-alo<Q(1,10**48)
    diff=max(abs(alo/omega-xi1/(1+xi1)),abs(ahi/omega-xi0/(1+xi0)))
    assert Q(row['err'])==diff

def verify_separated(row):
    name=row['design']
    h,eta,omega,xi,mass=[Q(row[key]) for key in ('h','eta','omega','xi','mass')]
    a,b=Q(1,4),Q(9,16) if name=='shifted far pair' else Q(3,4)
    if name=='photon-shaped':a,b=Q(17,20),Q(43,100)
    x=[a,a+h,b,b+h];z=a+h/2
    w=[Q(i,10) for i in ((2,1,3,4) if name=='reversed local weight' else (1,2,3,4))]
    sig=[0]+([v/optical_widths(100000)[0] for v in optical_widths(100000)[:8]] if name=='photon-shaped' else [1,2]*4)
    p=factors(x)
    calc,d2,pi=scale(x,w,z)
    C=sum(v*abs(e) for v,e in zip(sig,mul(p,p)))
    assert calc==omega and xi==eta*C/d2
    assert Q(row['eps2'])==max((b-z)**2*v for b,v in zip(x,pi))
    kernel_witness(x,w,z,{i:eta*s for i,s in enumerate(sig) if i},mass)
    corr=Q(0)
    for b,v in zip(x,pi):
        prodpoly=mul(p,factors([c for c in x if c!=b]))
        corr+=v*(z-b)*sum(vv*abs(e) for vv,e in zip(sig,prodpoly))/C
    f=xi/(1+xi)
    corr*=-2*f*f
    assert f==Q(row['leading']) and corr==Q(row['correction'])
    assert abs(mass/omega-f)==Q(row['error0']) and abs(mass/omega-f-corr)==Q(row['error1'])

def verify_semi(row):
    width=optical_widths(row['photons'])[:row['n']]
    assert [Q(x) for x in row['widths']]==width
    if row['design']=='two separated pairs':
        x=list(map(Q,['.45','.46','.85','.86']));w=list(map(Q,['.001','.001','.499','.499']));z=Q('.855')
    else:
        x=[Q('.84'),Q('.87')]
        w=[Q('.5'),Q('.5')] if row['design']=='two nearby' else [Q('.25'),Q('.75')]
        z=sum(a*b for a,b in zip(x,w))
    maxerr=max(abs(sum(v*a**j for a,v in zip(x,w))-z**j)/s for j,s in enumerate(width,1))
    assert maxerr==Q(row['min_scale_single'])<=1 and Q(row['exact'])==1
    omega,d2,_=scale(x,w,z);p=factors(x)
    assert omega==Q(row['omega'])
    C=sum(s*abs(c) for s,c in zip(width,mul(p,p)[1:]))
    assert C/d2==Q(row['leading_corner_xi'])

def check_nmr(path):
    data=json.loads(path.read_text(encoding='utf-8'))
    source=HERE.parent/'nmr'/'nmr_results.json'
    band=json.loads(source.read_text())['samples']['toluene']['rational_bands'][:2]
    assert {(Q(r['anchor']),Q(r['scale'])) for r in data}=={(z,s) for z in map(Q,['.66','.69','.72']) for s in [Q(1),Q('.5'),Q('.25')]} and len(data)==9
    for row in data:
        a,z,s=Q('.6'),Q(row['anchor']),Q(row['scale'])
        widths=[(Q(y)-Q(x))*s/2 for x,y in band]
        mass=Q(row['mass'])
        assert [Q(row['eta1']),Q(row['eta2'])]==widths
        kernel_witness([a],[1],z,dict(enumerate(widths,1)),mass)
        b=Q(row['node'])
        assert 0<b<1 and mass*z+(1-mass)*b==a-widths[0]
        assert mass*z*z+(1-mass)*b*b==a*a+widths[1]
        delta=z/a-1
        lo=sum((-1)**(j-1)*delta**j/j for j in range(1,39))
        hi=lo+delta**39/39
        kcost=2*widths[0]/a+widths[1]/a**2
        xlo,xhi=Q(row['rate_xi_lower']),Q(row['rate_xi_upper'])
        assert xlo<=kcost/hi**2<=kcost/lo**2<=xhi
        assert Q(row['rate_error'])==max(abs(x/(1+x)-mass) for x in (xlo,xhi))
        C=2*a*widths[0]+widths[1];xi=C/(z-a)**2;f=xi/(1+xi)
        correction=-2*f**2*(z-a)*widths[0]/C
        assert [xi,f,correction,abs(mass-f-correction)]==[Q(row[k]) for k in ('survival_xi','survival_leading','correction','error1')]
    print('PASS. Independently certified all nine NMR-precision two-window comparisons.')

def check(path):
    data=json.loads(path.read_text(encoding='utf-8'))
    for key,fn,count in [('cluster',verify_cluster,90),('separated',verify_separated,60),('semisynthetic',verify_semi,12)]:
        rows=data[key];assert len(rows)==count and len({(r['design'],r.get('h'),r.get('target',r.get('xi')),r.get('photons'),r.get('n')) for r in rows})==count
        for row in rows:fn(row)
    check_nmr(path.with_name('nmr-control.json'))
    print('PASS. Independently certified 90 clustered, 60 separated, 12 measured-width benchmarks.')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with assertions enabled')
    check(Path(sys.argv[1]) if len(sys.argv)>1 else HERE/'finite-results.json')

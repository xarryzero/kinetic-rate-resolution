"""Paired repeat bands, continuous-axis positive-law certificates, and real-data fits."""
import csv,json,math
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from scipy.optimize import linprog, minimize, minimize_scalar,least_squares
from scipy.stats import t as student

BASE=Path(__file__).resolve().parent
A=F(3,4)
T=F(400*5,3955)
Q=F(13,2)
LAGS=(0,400,800,1200,3600)
def average(v): return sum(v)/len(v)
def cov_mean(x,y):
    return sum((a-average(x))*(b-average(y)) for a,b in zip(x,y))/(len(x)*(len(x)-1))
def fieller(x,y):
    # The acceptance inequality is (Ybar-r Xbar)^2 <= q^2 VarMean(Y-rX).
    a=average(x)**2-Q*Q*cov_mean(x,x)
    b=-2*(average(x)*average(y)-Q*Q*cov_mean(x,y))
    c=average(y)**2-Q*Q*cov_mean(y,y)
    assert a>0 and b*b>4*a*c
    roots=sorted(np.roots(list(map(float,(a,b,c)))))
    den=10**8
    lo,hi=F(math.floor(roots[0]*den),den),F(math.ceil(roots[1]*den),den)
    vertex=-b/(2*a)
    assert lo<vertex<hi and min(a*r*r+b*r+c for r in (lo,hi))>=0
    return lo,hi
def atom_json(nodes,weights):
    return [{'x':str(x),'w':str(w)} for x,w in zip(nodes,weights) if w]
def moments(xs,ws):return [sum(w*x**j for w,x in zip(ws,xs)) for j in (1,2,3)]
def fixed_bands(rows):
    groups={}
    for r in rows:
        groups.setdefault(int(r['offset']),[]).append([F(r['rep'+str(i)]) for i in range(1,6)])
    means=[[average(col) for col in zip(*groups[lag])] for lag in LAGS]
    bands=[fieller(means[0],row) for row in means[1:]]
    return means,bands
def certify_max(bands,powers):
    # An LP proposes a physical atomic witness and a polynomial. All final
    # feasibility / domination and costs are certified over rationals.
    L,U=map(np.asarray,zip(*[(float(l),float(u)) for l,u in bands]))
    n=4096 if max(powers)>3 else 1024
    positive_mesh=[F(1,n*1000)]+[F(i,n) for i in range(1,n+1)]
    compact_mesh=[F(i,n) for i in range(n+1)]
    def solve(nodes,margin):
        xx=np.asarray(nodes,dtype=float)
        M=xx[None,:]**np.asarray(powers)[:,None]
        costs=(xx>=float(A)).astype(float)
        return linprog(-costs,A_ub=np.r_[M,-M],b_ub=np.r_[U-margin,-L-margin],
                       A_eq=np.ones((1,len(xx))),b_eq=[1],method='highs')
    inner,dual=solve(positive_mesh,1e-7),solve(compact_mesh,0)
    if not inner.success or not dual.success:
        assert bands[0][0]**3>bands[2][1], 'unresolved feasibility'
        return {'status':'incompatible by Jensen','jensen_margin':float(bands[0][0]**3-bands[2][1])}
    def rational_witness(nodes,solution):
        ids=np.flatnonzero(solution.x>1e-10)
        xs=[nodes[i] for i in ids]
        ws=[F(round(solution.x[i]*10**11),10**11) for i in ids]
        ws[np.argmax(ws)]+=1-sum(ws)
        mm=[sum(w*x**j for w,x in zip(ws,xs)) for j in powers]
        assert min(ws)>0 and all(l<=m<=u for m,(l,u) in zip(mm,bands))
        return xs,ws,mm
    low_nodes=[x for x in positive_mesh if x<A]
    zero=solve(low_nodes,1e-7)
    assert zero.success
    zx,zw,_=rational_witness(low_nodes,zero)
    xs,ws,mm=rational_witness(positive_mesh,inner)
    lo=sum(w for w,x in zip(ws,xs) if x>=A)
    slopes=-dual.ineqlin.marginals[:len(powers)]+dual.ineqlin.marginals[len(powers):]
    c=[F(round(float(x)*1e10),10**10) for x in [-dual.eqlin.marginals[0],*slopes]]
    def val(x):return c[0]+sum(a*x**j for j,a in zip(powers,c[1:]))
    # Check BOTH endpoints including survival zero, which is not in the primal mesh.
    # The target discontinuity is a grid knot. On each side the interpolation
    # deficit is bounded by max|p''|/(8 n^2). The grid test at the knot uses 1.
    gap=max(F(int(x>=A))-val(x) for x in (F(i,n) for i in range(n+1)))
    c[0]+=max(F(0),gap)+sum(j*(j-1)*abs(a) for j,a in zip(powers,c[1:]))/(8*n*n)
    up=c[0]+sum(v*(u if v>=0 else l) for v,(l,u) in zip(c[1:],bands))
    assert lo<=up and up-lo<F(1,1000)
    return {'status':'feasible','optimum_enclosure':[float(lo),float(up)],'witness':atom_json(xs,ws),'zero_tail_witness':atom_json(zx,zw),
            'witness_moments':list(map(float,mm)),'dual_coefficients':list(map(str,c)),'gap_bound':float(up-lo)}
def conventional(y,bands):
    x=np.linspace(.001,1,101)
    D=x[None,:]**np.arange(1,4)[:,None]
    y=np.asarray(y)
    def entry(nodes,w):
        pred=np.asarray(nodes)[None,:]**np.arange(1,4)[:,None]@w
        return {'predictions':pred.tolist(),'mass_ge_threshold':float(np.sum(np.asarray(w)[np.asarray(nodes)>=float(A)])),
                'rms_error':float(np.sqrt(np.mean((pred-y)**2))),
                'inside_all_three_bands':all(float(l)<=v<=float(u) for v,(l,u) in zip(pred,bands))}
    out={}
    for name,lam in [('NNLS',0.),('Tikhonov',1e-4)]:
        def fun(w):return (np.sum((D@w-y)**2)+lam*(w@w))/2
        def jac(w):return D.T@(D@w-y)+lam*w
        result=minimize(fun,np.ones(len(x))/len(x),jac=jac,method='SLSQP',
                    constraints=[{'type':'eq','fun':lambda w:w.sum()-1,'jac':lambda w:np.ones_like(w)}],
                    bounds=[(0,1)]*len(x),options={'maxiter':800,'ftol':1e-12})
        assert result.success and abs(result.x.sum()-1)<1e-7
        out[name]=entry(x,result.x)
    mono=minimize_scalar(lambda z:sum((z**j-obs)**2 for j,obs in enumerate(y,1)),bounds=(0,1),method='bounded')
    out['mono']=entry([mono.x],np.ones(1))
    fits=[]
    for y0 in ([.2,.7,.25],[.45,.85,.5],[.05,.9,.6]):
        f=least_squares(lambda b:b[2]*b[0]**np.arange(1,4)+(1-b[2])*b[1]**np.arange(1,4)-y,y0,
                        bounds=(0,1),ftol=1e-14,xtol=1e-14,gtol=1e-14,max_nfev=6000)
        fits.append(f)
    f=min(fits,key=lambda it:it.cost).x
    out['biexponential']=entry(f[:2],np.array([f[2],1-f[2]]))
    out['biexponential']['x_nodes']=f[:2].tolist()
    out['biexponential']['weights']=[float(f[2]),float(1-f[2])]
    return out
def case(rows):
    m,b=fixed_bands(rows)
    mean=[float(average(y)/average(m[0])) for y in m[1:]]
    l1,u1=b[0];l2,u2=b[1];v=u2-l1*l1
    other=l1-v/(A-l1)
    p=v/(v+(A-l1)**2)
    assert 0<other<A and 0<p<1 and l1<A
    pred=moments([A,other],[p,1-p])
    assert pred[:2]==[l1,u2]
    # p(x)=(x-other)^2/(A-other)^2. This polynomial dominates 1_[A,1],
    # with negative first-order coefficient and positive second-order coefficient.
    assert (u2-2*other*l1+other**2)/(A-other)**2==p
    vmin=max(F(0),l2-u1*u1)
    # Minimal constant background fraction in a one-rate plus background model.
    # The bound is monotone increasing in second moment and decreasing in first
    # in the physical wedge m1^2 <= m2 <= m1.
    floor_lb=float(vmin/(1-2*u1+l2)) if vmin else 0
    floor_limit=float(b[-1][1])
    # A support confined below A fits two moments; use strictly positive
    # nodes to show zero tail is also possible, except in incompatible boxes.
    centre=np.array(mean[:2]); lo=F(1,1000)
    mm=l1 if l1*l1<=l2 else max(l1,min(u1,F(str(float(l2)**.5))+F(1,10**8)))
    ss=max(l2,mm*mm)
    assert l1<=mm<=u1 and l2<=ss<=u2 and mm>lo
    hi=(ss-mm*lo)/(mm-lo)
    assert lo<=mm<=hi<A
    ww=(mm-lo)/(hi-lo)
    late_stress=list(b)
    late_stress[-1]=(max(F(0),b[-1][0]-F(3,100)),b[-1][1]+F(3,100))
    return {'late_3pp_systematic':certify_max(late_stress,(1,2,3,9)), 'windows_volts':[[float(c) for c in y] for y in m],'mean_ratios':mean,
       'fieller_bands':[list(map(float,bb)) for bb in b],'rational_bands':[list(map(str,bb)) for bb in b],
       'one_read_sup':float(min(F(1),u1/A)),'two_read_max':float(p),
       'two_read_lower_witness':atom_json([lo,hi],[1-ww,ww]),'two_read_maximizer':atom_json([A,other],[p,1-p]),
       'two_read_maximizer_predictions':list(map(float,pred)),'variance_lower':float(vmin),
       'one_rate_plus_floor_required_min_fraction':floor_lb,'late_measured_ratio_upper':floor_limit,
       'equal_absolute_channel_bias_to_erase_variance_lb':2*float(vmin)/(math.sqrt((1+2*float(u1))**2+4*float(vmin))+1+2*float(u1)),
       'three_read':certify_max(b[:3],(1,2,3)), 'four_read':certify_max(b,(1,2,3,9)),'fits':conventional(mean[:3],b[:3])}
def main():
    with (BASE/'echo_windows.csv').open(encoding='utf-8') as stream: rows=list(csv.DictReader(stream))
    out={'time_step_s':float(T),'sampling_origin_s':40*5/3955,'threshold_survival':float(A),'threshold_T2_s':-float(T)/math.log(float(A)),
         'lag_steps':[1,2,3,9],'simultaneous_family_size':16,'critical_t':float(Q),'family_coverage_lower':1-32*student.sf(float(Q),4),'samples':{}}
    for name in dict.fromkeys(row['sample'] for row in rows):
        out['samples'][name]=case([r for r in rows if r['sample']==name])
    (BASE/'nmr_results.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
    for name,s in out['samples'].items():print(name,s['variance_lower'],s['two_read_max'],s['three_read']['status'])
if __name__=='__main__':main()

"""Descriptive normalized fits to the same post-response gates as the confidence boxes."""
import json
from time import perf_counter
import numpy as np
from scipy.optimize import nnls,least_squares
from certify import HERE,STEP,bands,load_counts

def fit_counts(cnt):
    x=np.linspace(0,1,101); js=np.arange(1,10)
    A=x[None,:]**js[:,None];D=np.diff(np.eye(x.size),n=2,axis=0)
    y=np.array(cnt[1:])/cnt[0];l,u=map(lambda v:np.asarray(v,float),bands(cnt))
    half=(u-l)/2; scales=1/half; out={}
    def nonnegative(lam, inds):
        lhs=np.vstack([scales[inds,None]*A[inds],np.ones((1,len(x)))*1e3,lam*D])
        rhs=np.r_[scales[inds]*y[inds],1e3,np.zeros(len(x)-2)]
        w=nnls(lhs,rhs,maxiter=10000)[0];return w/w.sum()
    def summarize(xs,ws,start):
        p=(np.array(xs)[None,:]**js[:,None])@ws
        a,b=np.exp(-float(STEP)/np.array([1.,8.]))
        return dict(fast_fraction=float(sum(np.array(ws)[xs<=a])),middle_fraction=float(sum(np.array(ws)[(xs>a)&(xs<b)])),within_joint_bands=bool(np.all(p>=l)&np.all(p<=u)),rmse_ratio=float(np.sqrt(np.mean((p-y)**2))),wall_s=perf_counter()-start)
    st=perf_counter();w=nonnegative(0,np.arange(9));out['NNLS']=summarize(x,w,st)
    st=perf_counter()
    cv=[]
    for lam in (0.01,0.1,1.,10.,100.):
        sq=[]
        for j in range(9):
            use=np.arange(9)!=j;v=nonnegative(lam,use)
            sq.append((scales[j]*(A[j]@v-y[j]))**2)
        cv.append((float(np.mean(sq)),lam))
    lam=min(cv)[1]
    w=nonnegative(lam,np.arange(9));out['Tikhonov']=dict(**summarize(x,w,st),lambda_second_difference=lam)
    st=perf_counter()
    def residual(par):
        u,v,f=par
        return scales*(f*u**js+(1-f)*v**js-y)
    fits=[least_squares(residual,v,bounds=(0,1),max_nfev=3500,xtol=1e-11,ftol=1e-11,gtol=1e-11) for v in ([.2,.86,.05],[.6,.9,.25],[.7,.95,.3],[.9,.96,.95])]
    xx,yy,f=min(fits,key=lambda d:d.cost).x
    xx=np.array([xx,yy]);w=np.array([f,1-f]);out['biexponential']=dict(**summarize(xx,w,st),nodes_in_survival=xx.tolist(),weights=w.tolist())
    return out
if __name__=='__main__':
    rows=load_counts()
    result={n:fit_counts(rows[n,1]) for n in [12800,100000]}
    (HERE/'fits.json').write_text(json.dumps(result,indent=2)+'\n')

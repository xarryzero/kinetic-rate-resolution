"""Evaluate counting-budget robustness and an independently specified ratio-error allowance."""
from fractions import Fraction as F
import numpy as np,json
from analyse import solve
from certify import HERE, bands, bound, load_counts, verify

def main():
    data=load_counts()
    library=[];stress=[];result={}
    for n in (12800,100000):
        # A fixed library of global dual functions improves on reusing one function.
        # Every certificate in the library is valid on the full survival axis.
        chosen=[1,31,61,91,121,151,181,211,241,271]; certs=[]
        for i in chosen:
            for label in ('fast','outside'):
                c=solve(data[n,i],n,label);c['draw']=i;certs.append(c)
        library+=certs
        vals=[]
        for i in range(1,301):
            l,u=bands(data[n,i]); vals.append([min([1.]+[float(bound(c,l,u)) for c in certs if c['target']==label]) for label in ('fast','outside')])
        sensitivity=[]
        for bias in [F('0.005'),F('0.01')]:
            ss=[solve(data[n,1],n,label,bias) for label in ('fast','outside')]
            for c in ss:c['draw']=1
            stress+=ss;sensitivity.append(dict(absolute_ratio_bias=float(bias),fast_upper=min(1,float(F(ss[0]['dual']))),window_lower=max(0.,1-float(F(ss[1]['dual'])))))
        a=np.array(vals)
        result[n]=dict(quantiles=[.05,.50,.95],fast_upper_percentile=np.quantile(a[:,0],[.05,.50,.95]).tolist(),middle_lower_percentile=np.quantile(1-a[:,1],[.05,.50,.95]).tolist(),draws_certifying_majority_middle=int(np.count_nonzero(1-a[:,1]>.5)),bias_sensitivity=sensitivity)
    (HERE/'robustness_certificates.json').write_text(json.dumps(library+stress,indent=1)+'\n')
    (HERE/'sensitivity.json').write_text(json.dumps(result,indent=2)+'\n')
if __name__=='__main__':main()

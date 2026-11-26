"""Retrospective choice of one readout in the measured high-photon histogram."""
from fractions import Fraction as F
import json
from analyse import solve
from certify import HERE, STEP, load_counts
def main():
    data=load_counts(); base=[1,3,5]; full=[]
    for j in [None,2,4,6,7,8,9]:
        rows=base if j is None else sorted(base+[j])
        cert=solve(data[100000,1],100000,'outside',rows=rows)
        full.append(cert)
    (HERE/'gate_design_certificates.json').write_text(json.dumps(full,indent=1)+'\n')
    result=[dict(rows=c['rows'],middle_lower=max(0.,1-float(F(c['dual']))),
                 sharp_lower_upper=1-float(F(c['primal']))) for c in full]
    (HERE/'gate_design.json').write_text(json.dumps(result,indent=2)+'\n')
if __name__=='__main__': main()

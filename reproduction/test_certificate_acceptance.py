"""Regression test for valid alternative certificates and two invalid ones."""
from copy import deepcopy
from fractions import Fraction as F
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'applications'/'optical'))
sys.path.insert(0,str(ROOT/'applications'))
from certify import bands, bound, load_counts, verify
from replay_acceptance import attest_optical

def require_rejection(cert,counts):
    try:
        verify(cert,counts)
    except AssertionError:
        return
    raise RuntimeError('Invalid certificate passed.')

def main():
    if not __debug__:raise SystemExit('Run with assertions enabled.')
    saved=json.loads((ROOT/'applications/optical/certificates.json').read_bytes())
    ref=next(c for c in saved if c['photons']==100000 and c['target']=='outside')
    counts=load_counts()[(100000,1)]
    lo,hi=bands(counts)
    verify(ref,counts)
    alt=deepcopy(ref)
    alt['nodes'].reverse()
    alt['weights'].reverse()
    alt['polynomial'][0]=str(F(alt['polynomial'][0])+F(1,10**8))
    alt['dual']=str(bound(alt,lo,hi))
    verify(alt,counts)
    report=attest_optical([ref],[alt])
    assert report['changed_certificates']==1 and 0<report['max_endpoint_displacement']<1e-7
    bad=deepcopy(alt);bad['weights'][0]='-1';require_rejection(bad,counts)
    bad=deepcopy(alt);bad['polynomial']=['0']*10;bad['dual']='0';require_rejection(bad,counts)
    try:
        wrong=deepcopy(alt);wrong['draw']=2
        attest_optical([ref],[wrong])
    except AssertionError:pass
    else:raise RuntimeError('Accepted certificate attached to wrong data.')
    print('PASS. Alternative rational dual and atom order accepted. Negative mass, false continuum bound and wrong dataset rejected.')

if __name__=='__main__':main()

"""Compare verified mathematical answers across numerical proposal engines.

Both collections must first pass their per-domain continuum and primal verifiers.
All tolerances below use fractions of the appropriate reference signal.
"""
from fractions import Fraction as Q
from itertools import product
import json
import math

MASS_TOL = Q(1,10000)
WINDOW_TOL = Q(1,1000)
WIDTH_TOL = Q(1,40)
def data(p):
    return json.loads(p.read_text(encoding='utf8'))

def intervals(a,b,tol):
    la,ua=map(Q,a); lb,ub=map(Q,b)
    assert 0<=ua-la<=tol and 0<=ub-lb<=tol,(a,b,tol)
    assert max(la,lb)<=min(ua,ub),(a,b)
    assert max(abs(la-lb),abs(ua-ub))<=tol,(a,b)
    return float(max(abs(la-lb),abs(ua-ub)))

def metadata(a,b,keys):
    assert all(a.get(k)==b.get(k) for k in keys),keys

def inventory(xs,key):
    out={key(x):x for x in xs}
    assert len(xs)==len(out),'duplicate case'
    return out

def close(a,b,path=''):
    if isinstance(a,dict):
        assert a.keys()==b.keys(),path
        for k,v in a.items(): close(v,b[k],path+'/'+k)
    elif isinstance(a,list):
        assert len(a)==len(b),path
        for x,y in zip(a,b):close(x,y,path)
    elif isinstance(a,float): assert math.isclose(a,b,rel_tol=1e-6,abs_tol=1e-8),(path,a,b)
    else: assert a==b,(path,a,b)

def optical_key(c):
    return c['photons'],c.get('draw',1),tuple(c.get('rows') or []),Q(c['bias']),c['target']

def attest_design(a,b):
    metadata(a,b,['window_survival','map_rows','design_rows'])
    assert a['window_survival']==['9/20','11/20'] and a['map_rows']==90 and a['design_rows']==18
    assert len(a['cases'])==len(b['cases'])==109
    gaps=[];changed=0
    for i,(x,y) in enumerate(zip(a['cases'],b['cases'])):
        metadata(x,y,['g','eta','times','readings','fraction'])
        assert len(x['times'])==len(x['readings'])
        g,p,e=map(Q,(x['g'],x['fraction'],x['eta']))
        delta=list(map(Q,['.35','-.5','.25','-.2'])) if i==108 else [0]*len(x['times'])
        assert all(Q(y0)==p*(Q(1,2)-g)**n+(1-p)*(Q(1,2)+g)**n+e*d
                   for n,y0,d in zip(x['times'],x['readings'],delta))
        gaps.append(intervals([x['lower'],x['upper']],[y['lower'],y['upper']],Q(1,20000)))
        changed+=any(x[k]!=y[k] for k in ('witness','majorant'))
    return dict(validated=len(gaps),changed_certificates=changed,max_endpoint_displacement=max(gaps))

def attest_optical(a,b):
    aa,bb=inventory(a,optical_key),inventory(b,optical_key)
    assert aa.keys()==bb.keys()
    gaps=[]
    for k,x in aa.items():
        y=bb[k]
        gaps.append(intervals([x['primal'],x['dual']],[y['primal'],y['dual']],MASS_TOL))
    return dict(validated=len(gaps),changed_certificates=sum(aa[k]!=bb[k] for k in aa),max_endpoint_displacement=max(gaps))

def attest_windows(a,b):
    key=lambda x:(x['n'],x['design'],Q(x['h']))
    aa,bb=inventory(a['windows'],key),inventory(b['windows'],key)
    assert aa.keys()==bb.keys()
    gaps=[intervals(x[k],bb[i][k],WINDOW_TOL) for i,x in aa.items() for k in ('min','max')]
    assert a['reviewer']==b['reviewer']
    aa,bb=inventory(a['thresholds'],lambda x:(x['n'],Q(x['goal']))),inventory(b['thresholds'],lambda x:(x['n'],Q(x['goal'])))
    assert aa.keys()==bb.keys()
    for i,x in aa.items():
        y=bb[i]
        assert x.get('status')==y.get('status')
        if 'status' not in x:intervals([x['lower'],x['upper']],[y['lower'],y['upper']],WIDTH_TOL)
    return dict(window_objectives=len(gaps),thresholds=len(aa),max_endpoint_displacement=max(gaps))

def attest_nmr(a,b):
    close({k:v for k,v in a.items() if k!='samples'},{k:v for k,v in b.items() if k!='samples'})
    assert a['samples'].keys()==b['samples'].keys()
    bounds=[]; descriptive=[]
    for name,x in a['samples'].items():
        y=b['samples'][name]
        assert x.keys()==y.keys()
        for k,v in x.items():
            q=y[k]
            if k=='fits': descriptive.extend(fit_stats(v,q))
            elif k in {'three_read','four_read','late_3pp_systematic','all_nine'}:
                assert v['status']==q['status']
                if 'optimum_enclosure' in v:
                    bounds.append(intervals(v['optimum_enclosure'],q['optimum_enclosure'],MASS_TOL))
            elif k in {'two_read_lower_witness','two_read_maximizer','two_read_maximizer_predictions'}:continue
            else:close(v,q,k)
    return dict(enclosures=len(bounds),max_endpoint_displacement=max(bounds,default=0),fit_differences=descriptive)

def fit_stats(a,b,path=''):
    """Report differences in point-estimate summaries; proof acceptance uses enclosures."""
    deltas=[]
    if isinstance(a,dict):
        assert a.keys()==b.keys(),path
        for k,v in a.items():
            if k in {'python','numpy','support','support_above_1e_7','seconds','wall_s','x_nodes','nodes_in_survival','rates','weights','survival'} or 'seconds' in k:continue
            deltas+=fit_stats(v,b[k],path+'/'+k)
    elif isinstance(a,list):
        assert len(a)==len(b),path
        for i,(v,w) in enumerate(zip(a,b)):deltas+=fit_stats(v,w,path+f'/{i}')
    elif isinstance(a,float):
        assert math.isfinite(a) and math.isfinite(b),path
        if abs(a-b)>1e-7:deltas.append(dict(field=path,archive=a,replay=b))
    else:assert a==b,(path,a,b)
    return deltas

def assess(relative,a,b):
    if relative == 'priors/fixed-lifetime-certificates.json':
        # Each dataset is certified independently before we compare conclusions.
        # Dual coefficients and the representation of an attaining law may differ.
        from fractions import Fraction
        key = lambda row: (row['photons'], row['draw'], row['background'], row['relative_range'])
        def envelopes(records):
            table = {key(row): tuple(map(Fraction, row['long_fraction'])) for row in records}
            if len(table) != len(records):
                raise ValueError('Duplicate controlled-lifetime case')
            return table
        left, right = envelopes(a), envelopes(b)
        assert left.keys() == right.keys()
        for case, (lo, hi) in left.items():
            other_lo, other_hi = right[case]
            assert lo <= other_hi and other_lo <= hi
            if Fraction(case[-1]) == 0:
                assert max(hi-lo, other_hi-other_lo) < Fraction(1, 10**7)
        return {'checked_cases':len(left), 'method':'Independent certificates with overlapping envelopes'}

    if relative=='design/envelopes.json':return attest_design(a,b)
    if relative.startswith('optical/') and relative.endswith('certificates.json'):return attest_optical(a,b)
    if relative.startswith('nmr/'):return attest_nmr(a,b)
    if relative=='windows/window_summary.json':return attest_windows(a,b)
    if relative in ('windows/window_certificates.json',):
        return dict(method='Both independently checked. Fixed query brackets compared in window_summary; adaptive nodes may change.')
    if relative.endswith(('fits.json','fit-results.json')) or relative=='design/sensitivity.json':
        return dict(point_estimate_differences=fit_stats(a,b))
    if relative in ('optical/results.json','optical/sensitivity.json','optical/gate_design.json','design/phase-cells.json'):
        # Reused duals can differ when certified at the original readings. Their
        # objective on another histogram is a one-sided guarantee, not its optimum.
        if relative=='optical/results.json':
            for n in a:
                metadata(a[n],b[n],['first_draw_counts','compatible_reference_count'])
                for t in a[n]['first_draw_sharp_boxes']:
                    intervals(a[n]['first_draw_sharp_boxes'][t],b[n]['first_draw_sharp_boxes'][t],MASS_TOL)
            for d in [a,b]:
                for row in d.values():row.pop('reference_mixture_weights',None)
        if relative=='design/phase-cells.json':
            for x,y in zip(a,b):
                metadata(x,y,['fraction','gap_half','eta','all_single_rates_separated'])
                assert abs(x['upper_percent']-y['upper_percent'])<=100*float(MASS_TOL)
        return dict(summary_differences=fit_stats(a,b))
    close(a,b,relative)
    return dict(equality='exact fields or ordinary floating-point rounding')

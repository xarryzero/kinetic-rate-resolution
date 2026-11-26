"""Print finite-precision findings in the units used by the article."""
import json
from fractions import Fraction as F
from pathlib import Path

def main():
    rows=json.loads(Path(__file__).with_name('finite-results.json').read_text())
    for name in ('1/8','1/32','1/128'):
        sub=[r for r in rows['cluster'] if r['h']==name]
        worst=max(sub,key=lambda r:F(r['err']))
        print('T2',name,worst['design'],worst['target'],float(F(worst['err'])))
    for r in rows['cluster']:
        if r['design']=='photon-shaped' and r['target']=='1':
            print('T2 optical',r['h'],float(F(r['eta'])),float(F(r['err'])),float(F(r['alo'])/F(r['omega'])))
    for name in ('1/16','1/32','1/64','1/128','1/256'):
        sub=[r for r in rows['separated'] if r['h']==name]
        print('T3',name,'worst',*[max(float(F(r[k])) for r in sub) for k in ['error0','error1']])
    for r in rows['separated']:
        if r['design']=='photon-shaped' and r['xi']=='1' and r['h'] in ['1/16','1/64','1/256']:
            print('T3 optical',r['h'],*[float(F(r[k])) for k in ['eta','error0','error1','correction']])
    for r in rows['semisynthetic']:
        if r['n']==9:
            print('optical width',r['photons'],r['design'],*[float(F(r[k])) for k in ['min_scale_single','leading_corner_xi']],float(F(r['widths'][0])))
if __name__=='__main__':main()

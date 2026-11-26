"""Two echo windows at the measured toluene precision with known reference rate.

The synthetic reference is deliberately transparent. Both transition
predictions and the true finite extremum can be checked without fitting.
"""
from fractions import Fraction as F
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent

def cases():
    nmr=json.loads((HERE.parent/'nmr'/'nmr_results.json').read_text())
    bounds=nmr['samples']['toluene']['rational_bands'][:2]
    widths=[(F(v)-F(u))/2 for u,v in bounds]
    a=F(3,5)
    out=[]
    for z in [F(33,50),F(69,100),F(18,25)]:
        for p in [F(1),F(1,2),F(1,4)]:
            s,t=[v*p for v in widths]
            e=a-s
            var=a*a+t-e*e
            b=e-var/(z-e)
            M=var/(var+(z-e)**2)
            assert 0<b<e<z<1 and 0<M<1
            assert M*z+(1-M)*b==e and M*z*z+(1-M)*b*b==a*a+t
            dual=(b*b-2*b*(a-s)+a*a+t)/(z-b)**2
            assert dual==M
            C=2*a*s+t
            xi=C/(z-a)**2
            lead=xi/(1+xi)
            corr=-2*lead*lead*(z-a)*s/C # R=1, P=X-a, C1=s.
            # C in physical coordinates includes exp(k* t) factors.
            kcost=2*s/a+t/a**2
            delta=z/a-1
            L=sum((-1)**(i-1)*delta**i/i for i in range(1,31))
            U=L+delta**31/31
            kl,khi=kcost/U**2,kcost/L**2
            flo,fhi=kl/(1+kl),khi/(1+khi)
            out.append(dict(anchor=z,scale=p,eta1=s,eta2=t,mass=M,node=b,
                            rate_xi_lower=kl,rate_xi_upper=khi,rate_error=max(abs(M-flo),abs(M-fhi)),
                            survival_xi=xi,survival_leading=lead,correction=corr,error1=abs(M-lead-corr)))
    return out
if __name__=='__main__':
    rows=cases()
    Path(__file__).with_name('nmr-control.json').write_text(json.dumps(rows,default=str,indent=2)+'\n',encoding='utf-8')
    for row in rows:
        if row['scale']==1:
            print(float(row['anchor']),*[float(row[k]) for k in ('mass','rate_xi_lower','rate_error','survival_leading','correction','error1')])

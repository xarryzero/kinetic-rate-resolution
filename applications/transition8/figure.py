"""Plot the certified finite extrema and the finite error of the signed correction."""
import json
from fractions import Fraction
from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import ScalarFormatter

HERE=Path(__file__).resolve().parent
def num(s):return float(Fraction(s))
def main():
    data=json.loads((HERE/'finite-results.json').read_text())
    plt.rcParams.update({'font.family':'DejaVu Sans','font.size':8,'pdf.fonttype':42,
                         'axes.spines.right':False,'axes.spines.top':False})
    fig,(a,b)=plt.subplots(1,2,figsize=(7.45,2.75),layout='constrained',gridspec_kw={'width_ratios':[1.35,1]})
    xx=[2**(-2.3+4.6*i/250) for i in range(251)]
    a.plot(xx,[x/(1+x) for x in xx],c='#222831',label='Transition law',lw=1.6,zorder=4)
    for h,color,alpha,label in [('1/8','#E4AC6B',.55,'Six designs, h = 1/8'),('1/128','#187C8A',.82,'Six designs, h = 1/128')]:
        rows=[r for r in data['cluster'] if r['h']==h]
        bounds=[]
        for n in (0.25,0.5,1,2,4):
            points=[num(r['alo'])/num(r['omega']) for r in rows if num(r['target'])==n]
            bounds.append((n,min(points),max(points)))
        xx,lo,up=zip(*bounds)
        a.fill_between(xx,lo,up,color=color,alpha=alpha,label=label)
        a.scatter(xx,lo,c=color,s=8);a.scatter(xx,up,c=color,s=8)
    a.set_xscale('log',base=2);a.set_xticks([.25,.5,1,2,4],['¼','½','1','2','4'])
    a.set_ylim(.08,1.04);a.set_xlabel('Tolerance / critical tolerance, ξ')
    a.set_ylabel('Maximum hidden mass / mass scale')
    a.set_title('A   Approaching a common curve',loc='left',fontsize=9,weight='bold')
    a.legend(frameon=False,loc='upper left',fontsize=7.2)
    xs=[1/16,1/32,1/64,1/128,1/256]
    for label,k,col,marker in [('Leading law','error0','#5E6570','o'),('With signed correction','error1','#187C8A','s')]:
        ys=[max(num(r[k]) for r in data['separated'] if num(r['h'])==x) for x in xs]
        b.plot(xs,ys,marker=marker,ms=4,c=col,lw=1.5,label=label)
    b.set_yscale('log');b.set_xscale('log',base=2);b.set_xlim(.09,.0028)
    b.set_xticks(xs,['1/16','1/32','1/64','1/128','1/256'])
    b.tick_params(axis='x',labelsize=7);b.set_xlabel('Within-pair spacing in survival coordinates, h')
    b.set_ylabel('Largest normalized error')
    b.set_title('B   Accuracy for separated pairs',loc='left',fontsize=9,weight='bold')
    b.legend(frameon=False,fontsize=7.2,loc='upper right')
    for ax in [a,b]:ax.grid(axis='y',alpha=.20,linewidth=.5);ax.set_axisbelow(True)
    fig.savefig(HERE/'collapse.pdf',bbox_inches='tight',metadata={'CreationDate':None,'ModDate':None});plt.close(fig)
if __name__=='__main__':main()

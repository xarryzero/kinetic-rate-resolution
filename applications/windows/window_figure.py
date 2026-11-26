"""Draw the certified window bounds from their rational endpoints."""
import argparse,json
from fractions import Fraction as F
from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from check_windows import HERE

def plot(folder):
    s=json.loads((folder/'window_summary.json').read_text());rows=s['windows']
    fig,(ax,bx)=plt.subplots(1,2,figsize=(7.25,2.95),gridspec_kw={'width_ratios':[1.43,1]},layout='constrained')
    for n,color,marker,name in [(100000,'#006684','o','100,000 photons'),(12800,'#bd561a','s','12,800 photons')]:
        r=[a for a in rows if a['n']==n and a['design']=='all' and F(a['h'])<=8]
        ax.scatter([float(F(a['h'])) for a in r],[100*float(F(a['min'][0])) for a in r],s=17,marker=marker,c=color,label=name,zorder=3)
    ax.axvline(4.03,color='#514452',lw=1,ls='-.',zorder=1)
    ax.text(3.94,88,'4.03 ns\nLower endpoint = 0',fontsize=7.5,
            color='#514452',ha='right',va='top',bbox={'fc':'white','ec':'none','pad':1})
    ax.axhline(100,color='#555555',lw=1,ls='--')
    ax.text(7.95,96,'Compatible maximum',va='top',ha='right',fontsize=8,color='#3b3b3b')
    ax.axhline(50,color='#727272',lw=.7,ls=':')
    ax.set(xlim=(-.12,8.2),ylim=(-3,104),xlabel='Half-width about 4.03 ns (ns)',ylabel='First-gate signal in window (%)',title='A   How wide must the window be?')
    ax.legend(frameon=False,fontsize=8,loc='lower right')
    bars=[]
    for d in ['early','late','all']:
        r=next(a for a in rows if a['n']==100000 and a['design']==d and F(a['h'])==3)
        bars.append(100*float(F(r['min'][0])))
    bx.bar([0,1,2],bars,color=['#89959a','#5595a3','#006684'],width=.63)
    for i,v in enumerate(bars): bx.text(i,v+1.8,f'{v:.1f}%',ha='center',fontsize=9)
    bx.set_xticks([0,1,2],['1, 3, 5','1, 3, 5, 9','1 to 9'])
    bx.set(ylim=(0,59),ylabel='Guaranteed signal (%)',xlabel='Gates used with reference gate 0',title='B   Which gates locate the signal?')
    for axis in (ax,bx):
        axis.spines[['top','right']].set_visible(False)
        axis.tick_params(labelsize=8)
        axis.title.set_fontsize(10)
        axis.yaxis.grid(True,color='#ddd',lw=.5);axis.set_axisbelow(True)
        axis.xaxis.label.set_size(9);axis.yaxis.label.set_size(9)
    fig.savefig(folder/'window-resolution.pdf',metadata={'Title':'Fluorescence lifetime-window resolution','CreationDate':None,'ModDate':None})
    plt.close(fig)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--dir',type=Path,default=HERE);plot(p.parse_args().dir)

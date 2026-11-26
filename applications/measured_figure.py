"""Measured NMR and fluorescence data shown with calibrated bands and physical witnesses."""
import csv,json,sys
from fractions import Fraction as F
from pathlib import Path
import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/'optical'))
from certify import bands, STEP
plt.rcParams.update({'font.size':8.5,'pdf.fonttype':42,'axes.spines.top':False,'axes.spines.right':False})
fig,axes=plt.subplots(1,2,figsize=(8.1,3.15),layout='constrained')
blue='#006f73';orange='#b34617'; ink='#20334a'
opt=json.loads((HERE/'optical/results.json').read_text())['100000']
n=opt['first_draw_counts']; mu=np.array(n[1:])/n[0]; lo,hi=bands(n)
x=np.arange(1,10)*float(STEP)
axes[0].errorbar(x,mu,yerr=np.array([mu-np.array(lo,float),np.array(hi,float)-mu]),fmt='o',ms=3.4,
                 capsize=2,color=ink,label='Gate counts and joint bands')
grid=np.linspace(0,x[-1],150);weights=opt['reference_mixture_weights']
pred=weights[0]*np.exp(-grid/.48)+weights[1]*np.exp(-grid/4.03)+weights[2]
axes[0].plot(grid,pred,color=blue,lw=1.7,label='Law at control lifetimes')
axes[0].set(xlabel='Delay from first gate (ns)',ylabel='Signal relative to first gate',title='Mixed-dye fluorescence')
axes[0].legend(frameon=False,fontsize=7.4)
data=json.loads((HERE/'nmr/nmr_results.json').read_text())
nmr=data['samples']['toluene']; tau=data['time_step_s']; t=np.arange(1,4)*tau
m=np.array(nmr['mean_ratios'][:3]);b=np.array(nmr['fieller_bands'][:3])
axes[1].errorbar(t,m,yerr=[m-b[:,0],b[:,1]-m],fmt='o',color=ink,ms=3.7,capsize=3,label='Ratios and joint bands',zorder=4)
u=np.linspace(0,3,151)
def plot_law(xs,ws,style,label,color):
    axes[1].plot(tau*u,np.array(ws)@np.array(xs)[:,None]**u,style,color=color,lw=1.6,label=label)
fit=nmr['fits']['biexponential']
plot_law(fit['x_nodes'],fit['weights'],'-','Two-rate fit (0% long)',blue)
wit=nmr['three_read']['witness']
plot_law([float(F(v['x'])) for v in wit],[float(F(v['w'])) for v in wit],'--','Feasible law (64.21% long)',orange)
axes[1].set(xlabel='Delay from reference window (s)',ylabel='Signal relative to reference window',title='Toluene transverse relaxation')
axes[1].legend(frameon=False,fontsize=7.4)
fig.savefig(HERE/'measured-curves.pdf',metadata={'CreationDate':None,'ModDate':None})

"""Plot certified window bounds and test disjointness from every single-rate signal."""
from fractions import Fraction as F
from pathlib import Path
import json

import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
import numpy as np

HERE=Path(__file__).resolve().parent
cases=json.loads((HERE/'envelopes.json').read_text())
rows=cases['cases'][:cases['map_rows']]
def one_rate_possible(row):
    times=row['times']; e=2*F(row['eta'])
    readings=list(map(F,row['readings']))
    lo=[max(F(0),x-e) for x in readings]
    hi=[min(F(1),x+e) for x in readings]
    return all(a**j<=b**i for i,a in zip(times,lo) for j,b in zip(times,hi))
ws=sorted({F(r['fraction']) for r in rows}); gs=sorted({F(r['g']) for r in rows})
et=sorted({F(r['eta']) for r in rows})
mpl.rcParams.update({'font.size':9,'pdf.fonttype':42,'axes.spines.top':False,'axes.spines.right':False})
fig,axes=plt.subplots(1,3,figsize=(8.0,3.15),layout='constrained',sharey=True)
labels=[]
for ax,w in zip(axes,ws):
    arr=np.empty((len(et),len(gs))); spots=[]
    for r in rows:
        if F(r['fraction'])!=w: continue
        i,j=et.index(F(r['eta'])),gs.index(F(r['g']))
        arr[i,j]=100*float(F(r['upper']))
        if not one_rate_possible(r): spots.append((j,i))
        labels.append(dict(fraction=str(w),gap_half=r['g'],eta=r['eta'],upper_percent=arr[i,j],
                           all_single_rates_separated=not one_rate_possible(r)))
    im=ax.imshow(arr,origin='lower',cmap='viridis',vmin=0,vmax=100,aspect='auto',interpolation='none')
    for j,i in spots:
        ax.plot(j,i,'o',markersize=4,markerfacecolor='white',markeredgecolor='#172036',markeredgewidth=.55)
    ax.set_title(f'Fast amplitude {float(w):.0%}')
    ax.set_xticks(range(len(gs)),[f'{2*float(g):.2f}' for g in gs],rotation=45)
    ax.set_yticks(range(len(et)),[f'{100*float(e):g}' for e in et])
axes[0].set_ylabel('Reading half-width (%)')
fig.supxlabel('Separation in one-step survival, $X_2-X_1$',fontsize=10)
bar=fig.colorbar(im,ax=axes,pad=.02,shrink=.77)
bar.set_label('Maximum window mass (%)')
fig.savefig(HERE/'phase-map.pdf',metadata={'CreationDate':None,'ModDate':None})
(HERE/'phase-cells.json').write_text(json.dumps(labels,indent=1)+'\n')

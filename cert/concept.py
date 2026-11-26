"""Regenerate the conceptual figure and exact design figures from rational inputs."""
from fractions import Fraction as F
from itertools import combinations
from math import factorial, prod
from pathlib import Path
import json

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

HERE = Path(__file__).resolve().parent
ref = [(F(3,8), F(1,2)), (F(5,8), F(1,2))]
alt = [(F(1,4), F(1,8)), (F(1,2), F(3,4)), (F(3,4), F(1,8))]

def value(law, t):
    return sum(w*x**t for x,w in law)

def design(channels):
    def cost(rows):
        return factorial(6)*sum(F(2**t, abs(prod(t-i for i in (0,*rows) if t!=i))) for t in rows)
    return min((cost(rows),rows) for rows in combinations(channels,6))

def main():
    if not __debug__:
        raise RuntimeError("Rerun with Python assertions enabled.")
    delta = [value(alt,j)-value(ref,j) for j in range(5)]
    assert delta == [0,0,0,0,F(3,4096)]
    c6,i6 = design(range(1,7))
    c7,i7 = design(range(1,8))
    mass7 = 1/(F(3,2)+c6/c7)
    assert (c6,c7,mass7)==(728,F(2132,7),F(82,319))
    summary = {"reference":[[str(x),str(w)] for x,w in ref],
               "extremizer":[[str(x),str(w)] for x,w in alt],
               "fourth_reading_difference":str(delta[-1]),
               "design_6":{"times":i6,"cost":str(c6),"limit":"2/5"},
               "design_7":{"times":i7,"cost":str(c7),"limit":str(mass7)}}
    (HERE/"design-check.json").write_text(json.dumps(summary,indent=2)+"\n",encoding="utf8")
    plt.rcParams.update({"font.size":9, "axes.spines.top":False, "axes.spines.right":False,
                         "pdf.fonttype":42, "font.family":"DejaVu Sans"})
    fig,(left,right)=plt.subplots(1,2,figsize=(6.75,2.53))
    fig.subplots_adjust(left=.085,right=.975,bottom=.22,top=.84,wspace=.41)
    teal,orange,grey="#185f6e","#a34827","#e4e9ed"
    for law,color,marker,label in [(ref,teal,"o","Reference"),(alt,orange,"s","Extremizer")]:
        x=[-np.log(float(u)) for u,v in law]; y=[100*float(v) for u,v in law]
        left.vlines(x,0,y,color=color,linewidth=2)
        left.plot(x,y,linestyle="",color=color,marker=marker,markersize=4.6,label=label)
    left.set(xlabel=r"Rate $K\tau$",ylabel="Initial signal (%)",ylim=(0,83),xlim=(.16,1.48),yticks=[0,25,50,75])
    left.set_xticks([.3,.7,1.1,1.4])
    left.legend(frameon=False,loc="upper right",fontsize=7.2,handletextpad=.05)
    left.set_title("A   Two rate distributions",loc="left",fontweight="bold",fontsize=10)
    t=np.linspace(.8,4.25,250)
    def signal(law):return sum(float(w)*float(x)**t for x,w in law)
    right.axhspan(-.03,.03,color=grey)
    right.axhline(0,color="#999999",lw=.6)
    right.plot(t,100*(signal(alt)-signal(ref)),color=teal,linewidth=1.7)
    right.scatter([1,2,3,4],[100*float(x) for x in delta[1:]],s=19,facecolor="white",edgecolor=teal,zorder=3)
    right.set(xlabel=r"Reading time $t/\tau$",ylabel="Difference (percentage points)",xlim=(.78,4.27),xticks=[1,2,3,4],ylim=(-.043,.12),yticks=[-.03,0,.03,.06,.09,.12])
    right.set_title("B   What the instrument sees",loc="left",fontweight="bold",fontsize=10)
    fig.savefig(HERE/"concept.pdf",metadata={"CreationDate":None,"ModDate":None})
    plt.close(fig)
    print(json.dumps(summary))

if __name__=="__main__":
    main()

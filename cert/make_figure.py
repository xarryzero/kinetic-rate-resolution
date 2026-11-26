"""Rebuild the two-panel vector figure from the exact study outputs."""
from fractions import Fraction
import json
from math import exp
from pathlib import Path
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas
root=Path(__file__).resolve().parents[1]
c=Canvas(str(root/"cert"/"resolution.pdf"),pagesize=(574,203),invariant=1)
ink="#233640"; blue="#216483"; green="#13796b"; light="#d7e9ed"
def paint(x):return HexColor(x)
def text(x,y,s,size=8,color=ink,bold=False):
    c.setFillColor(paint(color));c.setFont("Helvetica-Bold" if bold else "Helvetica",size);c.drawString(x,y,s)
def line(x1,y1,x2,y2,color=ink,width=0.8):
    c.setStrokeColor(paint(color));c.setLineWidth(width);c.line(x1,y1,x2,y2)
def dot(x,y,r=2.4):
    c.setFillColor(paint(blue));c.circle(x,y,r,fill=1,stroke=0)
def path(coords,clr,fill=False):
    p=c.beginPath(); p.moveTo(*coords[0])
    for xy in coords[1:]:p.lineTo(*xy)
    if fill:p.close();c.setFillColor(paint(clr))
    c.setStrokeColor(paint(clr));c.setLineWidth(1.5);c.drawPath(p,fill=int(fill),stroke=int(not fill))
def panel(x0,x1,y0,y1,xt,yt,xmax,yrange):
    lo,hi=yrange
    X=lambda x:x0+(x1-x0)*x/xmax
    Y=lambda y:y0+(y1-y0)*(y-lo)/(hi-lo)
    for x,label in xt:line(X(x),y0-3,X(x),y0);text(X(x)-5,y0-13,label)
    for y,label in yt:line(x0-3,Y(y),x1,Y(y),"#e3e6e6",.6);text(x0-26,Y(y)-3,label)
    line(x0,y0,x1,y0);line(x0,y0,x0,y1)
    return X,Y
text(9,184,"A   Central mass at the tenth-power scale",10,bold=True)
X,Y=panel(38,266,44,164,[(0,"0"),(.01,".01"),(.02,".02"),(.03,".03")],
          [(.40,".400"),(.41,".410"),(.42,".420"),(.43,".430")],.032,(.397,.433))
h=1/32
path([(X(0),Y(.4)),(X(h),Y(.4+h)),(X(h),Y(.4))],light,True)
line(X(0),Y(.4),X(h),Y(.4),green)
for v in json.loads((root/"cluster/nested_results.json").read_text()):
    x=float(Fraction(v["h"]))
    if x<=h:dot(X(x),Y(v["mass"]))
text(67,174,"exact optima and certified finite-error band",8)
text(97,16,"cluster parameter h")
text(300,184,"B   A certificate for two tablet-rate tails",10,bold=True)
X,Y=panel(331,565,44,164,[(0,"0"),(.008,".008"),(.016,".016"),(.032,".032"),(.04,".04")],
          [(0,"0"),(1,"1"),(2,"2"),(3,"3")],.043,(0,3))
for l,r in [(0,.008),(.032,.043)]:
    c.setFillColor(paint("#e7efeb"));c.rect(X(l),Y(0),X(r)-X(l),Y(3)-Y(0),fill=1,stroke=0)
a=exp(-30*.008)
d=json.loads((root/"cert/tablet-exact.json").read_text())["center_coordinate"]["midpoint"]
gap=lambda x:(x-d)**2*(x+2*d)
pts=[]
for i in range(600):
    k=.043*i/599; q=gap(exp(-30*k))/gap(a)
    if 0<=q<=3:pts.append((X(k),Y(q)))
path(pts,blue)
for l,r,v in [(0,.008,1),(.008,.032,0),(.032,.043,1)]:
    line(X(l),Y(v),X(r),Y(v),green,1.4)
dot(X(.008),Y(1))
text(352,174,"majorant (blue) and tail indicator (green)",8)
text(389,16,"physical rate per minute")
c.showPage();c.save()

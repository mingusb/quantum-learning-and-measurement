"""Plot the contact sets and the outcome of the two-body collision."""
import json, csv, math
import numpy as np
from figures import Plot, sea, clay, ink, slate,lilac,grey,light,HexColor
from locations import data

def figure():
    cfg=json.loads((data/'counterflow.json').read_text(encoding='utf-8'))
    rows=np.genfromtxt(data/'counterflow.csv',delimiter=',',names=True)
    f=Plot('capture.pdf',464,195,'Contacts gained and lost under shear, and possible outcomes of a collision')
    f.label(1,181,'a',10,sea,bold=True);f.label(15,181,'Who makes contact?',9,ink,bold=True)
    f.label(213,181,'b',10,sea,bold=True);f.label(226,181,'Which orbits cross the horizon?',9,ink,bold=True)
    x0,y0,R=96,92,54
    a=1/math.cos(.82);b=1/math.cosh(.82)
    def ring(a,b,col,dash=(),w=1.4):
        f.c.setStrokeColor(HexColor(col));f.c.setLineWidth(w)
        f.c.setDash(list(dash),0);f.c.ellipse(x0-R*a,y0-R*b,x0+R*a,y0+R*b,fill=0,stroke=1)
    def fill(a,b,col):
        f.c.setFillColor(HexColor(col));f.c.ellipse(x0-R*a,y0-R*b,x0+R*a,y0+R*b,fill=1,stroke=0)
    fill(1,1,'#F5DFD0');fill(a,b,'#CAE8E1')
    f.c.saveState()
    cp=f.c.beginPath();cp.ellipse(x0-R,y0-R,2*R,2*R)
    f.c.clipPath(cp,stroke=0,fill=0)
    fill(a,b,grey)
    f.c.restoreState()
    ring(1,1,clay,(3,2),1.35);ring(a,b,sea)
    f.label(x0,y0-2,'Retained',8,ink,'mid',True)
    f.line(72,140,49,153,clay,.7)
    f.label(45,150,'Lost',8,clay,'right',True)
    f.line(162,80,183,58,sea,.7)
    f.label(186,46,'Gained',8,sea,'right',True)
    f.label(x0,16,'Impact parameters',8.1,ink,'mid')
    f.label(x0,5,'Exaggerated constant tide',7.6,slate,'mid')
    X=lambda z:244+211*(z+160)/320
    Y=lambda z:36+119*z/56
    f.label(X(-160),162,'Radius in gravitational radii',7.9,slate)
    for j in [0,10,20,30,40,50]:
        f.line(X(-160),Y(j),X(160),Y(j),light,.5)
        f.label(X(-160)-4,Y(j)-2.6,j,7.4,slate,'right')
    for j in [-160,-80,0,80,160]:
        f.label(X(j),Y(0)-12,j,7.6,slate,'mid')
    f.label(X(0),5,'Proper time from turn or crossing (GM/c³)',7.9,ink,'mid')
    rh=1+math.sqrt(1-cfg['parameters']['a']**2)
    f.line(X(-160),Y(rh),X(160),Y(rh),slate,.85,(3,2))
    f.line(X(0),Y(0),X(0),Y(52),light,.6)
    for i,col,style in [(0,lilac,()),(1,clay,(4,2)),(3,sea,())]:
        s=rows[rows['branch']==i]
        t=s['proper_time_M'];r=s['radius_M']
        tx=t-cfg['reference_M'][i]/(2 if i<2 else 1.)
        u=np.linspace(-160,160 if i<2 else 0,480)
        rr=np.interp(u,tx,r)
        f.stroke(zip(map(X,u),map(Y,rr)),col,1.65,style)
        f.dot(X(0),Y(cfg['r_turn'][i] if i<2 else rh),col,1.8)
    f.label(X(12),Y(42),'No collision',8.1,lilac,'left',True)
    f.label(X(12),Y(36.8),'L = +6 and −6',7.6,slate)
    f.line(X(50),Y(34),X(80),Y(24),lilac,.65)
    f.label(X(17),Y(5.5),'Two fragments',8,sea,'left',True)
    f.line(X(0)+2,Y(rh)+2,X(14),Y(6.5),sea,.7)
    f.label(X(-151),Y(4),'Horizon',7.3,slate)
    f.end()
if __name__=='__main__':figure()


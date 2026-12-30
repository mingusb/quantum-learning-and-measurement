"""Figure of two readout laws on the same 200-panel Earth template.

Run after receiver.py and guarded_check.py. Uses stored decimal controls.
"""
import csv,json,numpy as np
from locations import data
from figures import Plot,ink,sea,clay,slate,light,lilac,grey

def values(name):
    with (data/name).open(encoding='utf8') as a:return list(csv.DictReader(a))

def plot():
    rows=values('profile_intervals.csv')
    stored=values('receiver_controls.csv')
    prot=values('guarded_controls.csv')
    digits=json.loads((data/'guarded.json').read_text())
    t=np.array([float(q['time_s']) for q in stored])/1000.
    assert len(t)==len(prot)==600 and all(float(q['time_s'])/1000.==u for q,u in zip(prot,t))
    blk=np.array([int(q['block']) for q in stored])
    eff=np.array([[float(q['effective_'+k]) for k in ('plus','cross')] for q in stored])
    b=np.array([float(q['strength_b']) for q in prot])[::3]
    P=np.r_[1.,np.cumprod((1.+199./9801*b*b)**(-.5))]
    old=.99**np.arange(201)
    assert abs(P[-1]-digits['P_lower'])<1.e-12 and max(b)<1.
    pl=Plot('timing.pdf',472,359,'The best time to read a phase depends on where coherence is lost')
    def panel(left,top,tag,title,unit,rng,ticks,fmt,foot):
        u=left+34
        v=left+215
        floor=top-135
        head=top-28
        x=lambda tt:u+(v-u)*tt/100
        y=lambda a:floor+(head-floor)*(a-rng[0])/(rng[1]-rng[0])
        pl.label(left,top,tag,10.4,sea,bold=True)
        pl.label(left+15,top,title,8.7,ink,bold=True)
        pl.label(u,top-16,unit,7.7,slate)
        if tag=='b':
            for j in range(1,6):
                a,c=min(t[blk==j]),max(t[blk==j])
                if j%2:pl.box(x(a),floor,x(c)-x(a),head-floor,grey)
                if j>1:pl.line(x(a),floor,x(a),head,light,.5)
                pl.label(x((a+c)/2),head-8,str(j),7.5,slate,'mid',True)
        for z in ticks:
            pl.line(u,y(z),v,y(z),light if z!=0 else slate,.52)
            pl.label(u-5,y(z)-2.6,fmt(z),7.7,slate,'right')
        for j in range(5):pl.label(x(25*j),floor-11,str(25*j),7.7,slate,'mid')
        pl.label((u+v)*.5,floor-25,foot+' (thousand seconds)',7.9,ink,'mid')
        return x,y
    x,y=panel(2,346,'a','Sensitivity after fitting the background','Fraction of the ideal slope',
              (0,.006),[0,.002,.004,.006],lambda z:f'{100*z:.1f}%','Longest block')
    for v,col,ds in [(1.,sea,()),(.99,clay,(5,2))]:
        seq=sorted((int(r['max_panels'])/2,int(r['lower_x_1e16'])/1e16)
                   for r in rows if r['partition']=='any' and float(r['visibility_per_panel'])==v)
        pl.stroke([(x(u),y(a)) for u,a in seq],col,1.55,ds)
        for u,a in seq:
            if u in (5,25,50,75,100):pl.dot(x(u),y(a),col,1.55)
    pl.label(x(38),y(.00468),'No loss',7.8,sea,bold=True)
    pl.label(x(33),y(.00232),'Stored qubit dephases',7.6,clay,bold=True)
    end=next(int(r['lower_x_1e16'])/1e16 for r in rows if r['partition']=='equal' and float(r['visibility_per_panel'])==.99 and int(r['max_panels'])==200)
    pl.dot(x(100),y(end),lilac,2.4)
    pl.label(x(95),y(end)-2.3,'One final readout',7.6,lilac,'right',True)
    x,y=panel(244,346,'b','Five readouts with memory loss','Effective weight per sample',
              (-.5,.5),[-.4,-.2,0,.2,.4],lambda z:f'{z:.1f}','Elapsed time')
    for k,col,ds in [(0,lilac,(4,1.8)),(1,sea,())]:
        pl.stroke([(x(u),y(a)) for u,a in zip(t,eff[:,k])],col,1.55,ds)
    pl.label(x(4),y(-.335),'Plus',7.6,lilac,bold=True)
    pl.label(x(4),y(-.081),'Cross',7.6,sea,bold=True)
    x,y=panel(2,167,'c','One readout with protected memory','Interrogation strength',
              (0,1.),[0,.25,.5,.75,1],lambda z:f'{z:.2f}','Elapsed time')
    pl.line(x(0),y(1),x(100),y(1),clay,1.4,(5,2))
    pl.label(x(50),y(.872),'Full strength',7.9,clay,'mid',True)
    pl.stroke([(x(u),y(a)) for u,a in zip(t,np.repeat(b,3))],sea,1.55)
    pl.label(x(50),y(.557),'Optimized',8,sea,'mid',True)
    x,y=panel(244,167,'d','Visibility before the final readout','Fraction of the initial coherence',
              (0,1.),[0,.25,.5,.75,1],lambda z:f'{z:.2f}','Elapsed time')
    pl.stroke([(x(j*.5),y(a)) for j,a in enumerate(P)],sea,1.6)
    pl.stroke([(x(j*.5),y(a)) for j,a in enumerate(old)],clay,1.55,(5,2))
    for a,col in ((P[-1],sea),(old[-1],clay)):
        pl.dot(x(100),y(a),col,2.2)
        pl.label(x(100),y(a)+(16 if col==sea else 6),'%.3f'%a,7.7,col,'right',True)
    pl.label(x(32),y(.847),'Protected',7.8,sea,bold=True)
    pl.label(x(16),y(.280),'Full strength',7.6,clay,bold=True)
    pl.end()

if __name__=='__main__':plot()


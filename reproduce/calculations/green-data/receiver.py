"""Decode a certified Earth-template measurement and compute physical scales."""
import numpy as np, csv, json, math
from profile_check import e_int, verify, E_SCALE, CTRL, DEN, WT, EI
from locations import base,data
from figures import Plot, ink,sea,clay,slate,lilac,light,grey

def decode(d,e,w):
    dist=d['mix']
    lengths=dist[0]['lengths']
    assert all(x['lengths']==lengths for x in dist)
    q=np.array([x['weight'] for x in dist],float)
    q/=q.sum()
    g=np.einsum('i,ijk->jk',q,np.array([x['h'] for x in dist],float)/CTRL)
    g-=w@g
    blocks=np.repeat(np.arange(len(lengths)),np.array(lengths)*3)
    vis=(d['v100']/100.)**np.array(lengths)
    u=np.array([np.max(np.linalg.norm(g[blocks==j,:],axis=1)) for j in range(len(lengths))])/vis
    g/=np.linalg.norm(u)
    u/=np.linalg.norm(u)
    h=g/(vis*u)[blocks,None]
    assert np.linalg.norm(w@g)<2.e-14 and abs(np.linalg.norm(u)-1)<1e-14
    assert np.max(np.linalg.norm(h,axis=1))<1+1.e-13
    eta=((e*g).sum(axis=1)@w)/(np.linalg.norm(e,axis=1)@w)
    assert d['bounds']['lo16']/EI-1e-14<=eta<=d['bounds']['hi16']/EI+1e-14
    return blocks,vis,u,h,g,eta

def figure(rows,t,blocks,g):
    pl=Plot('receiver.pdf',464,201,'Reset times for a tidal measurement with two unknown background components')
    X0,X1,Y0,Y1=40,218,39,165
    xx=lambda n:X0+n/200*(X1-X0)
    yy=lambda n:Y0+n/.006*(Y1-Y0)
    pl.label(1,186,'a',10,sea,bold=True)
    pl.label(17,186,'Sensitivity after fitting the background',8.6,ink,bold=True)
    pl.label(X0,173,'Fraction of the ideal slope',7.6,slate)
    for k in [0,.001,.002,.003,.004,.005,.006]:
        pl.line(X0,yy(k),X1,yy(k),light,.48)
        pl.label(X0-4,yy(k)-2.5,f'{100*k:.1f}%',7.6,slate,'right')
    for j in [0,50,100,150,200]:
        pl.label(xx(j),Y0-12,str(j//2),7.6,slate,'mid')
    pl.label((X0+X1)/2,8,'Longest allowed block (thousand seconds)',7.9,ink,'mid')
    for b,col,line in [(100,sea,()),(99,clay,(5,1.8))]:
        seq=sorted((x['max'],x['bounds']['lo16']/EI) for x in rows.values() if not x['fixed'] and x['v100']==b)
        pl.stroke([(xx(n),yy(y)) for n,y in seq],col,1.6,line)
        for n,y in seq:
            if n in (10,50,100,150,200):pl.dot(xx(n),yy(y),col,1.7)
    pl.label(xx(76),yy(.00485),'No loss',8,sea,bold=True)
    pl.label(xx(67),yy(.00224),'99% per 500 s',8,clay,bold=True)
    y1=rows['equal-99-200']['bounds']['lo16']/EI
    pl.dot(xx(200),yy(y1),lilac,2.35)
    pl.label(xx(191),yy(y1)-2.6,'Single readout',7.8,lilac,'right',True)
    x0,x1,y0,y1=273,456,39,165
    x=lambda time:x0+time/1.e5*(x1-x0)
    y=lambda v:y0+(v+.5)*(y1-y0)
    pl.label(240,186,'b',10,sea,bold=True)
    pl.label(256,186,'Five readouts in one exposure',8.6,ink,bold=True)
    pl.label(x0,173,'Effective weight per sample',7.6,slate)
    for j in np.unique(blocks):
        a,b=min(t[blocks==j]),max(t[blocks==j])
        if j%2==0:pl.box(x(a),y0,x(b)-x(a),y1-y0,grey)
        if j:pl.line(x(a),y0,x(a),y1,light,.65)
        pl.label(.5*(x(a)+x(b)),y1-9,str(j+1),7.6,slate,'mid',True)
    for v in [-.4,-.2,0,.2,.4]:
        pl.line(x0,y(v),x1,y(v),light if v else slate,.5)
        pl.label(x0-5,y(v)-2.5,f'{v:.1f}',7.6,slate,'right')
    for j in range(5):
        pl.label(x(25000*j),y0-12,str(j*25),7.6,slate,'mid')
    for k,col,ds in [(0,lilac,(4,1.8)),(1,sea,())]:
        pl.stroke([(x(time),y(u)) for time,u in zip(t,g[:,k])],col,1.55,ds)
    pl.label(x(3900),y(-.353),'Plus',7.8,lilac,bold=True)
    pl.label(x(3800),y(-.094),'Cross',7.8,sea,bold=True)
    pl.label((x0+x1)/2,8,'Elapsed time (thousand seconds)',7.9,ink,'mid')
    pl.end()

def main():
    with (data/'profile_witness.json').open() as h:rows=json.load(h)
    record=rows['any-99-200']
    assert record['bounds']==verify(record)
    e=np.array(e_int(),float)/float(E_SCALE)
    w=np.array(WT)/DEN
    t=(np.arange(200)[:,None]*500+np.array([0,250,500])[None,:]).ravel()
    b,v,u,h,g,eta=decode(record,e,w)
    with (data/'receiver_controls.csv').open('w',newline='',encoding='utf-8') as f:
        wr=csv.writer(f)
        wr.writerow(['block','time_s','simpson_weight_over_1200','Fplus_per_1e-44','Fcross_per_1e-44',
                     'block_visibility','sign_weight','h_plus','h_cross','radius_fraction','axis_angle_radians',
                     'effective_plus','effective_cross'])
        for j,c in enumerate(b):
            wr.writerow([c+1,t[j],WT[j],*e[j],v[c],u[c],*h[j],math.sqrt(np.linalg.norm(h[j])),
                         math.atan2(h[j,1],h[j,0])/2,*g[j]])
    diameter=1.5e-6
    mass=2000*math.pi/6*diameter**3
    moment=mass*diameter**2/2
    hbar=6.62607015e-34/(2*math.pi)
    chi=moment*1e5*1e-44*(w@np.linalg.norm(e,axis=1))/(2*hbar)
    W=1e-39*(((1e5-t)*w)@e)
    z=np.linalg.norm(W)
    # Integrate two first-order scalar responses using the piecewise quadratic interpolant
    # for the acceleration. Five Gauss nodes per panel integrate the second variation.
    J=np.zeros(2)
    q=0.
    from numpy.polynomial.legendre import leggauss
    nodes,weights=leggauss(5)
    for j in range(200):
        f,m,l=e[3*j:3*j+3]
        a=f
        d=4*m-3*f-l
        c=2*(l+f-2*m)
        for x,cw in zip((1+nodes)/2,weights/2):
            jj=J+500*x*(a+x*(d/2+x*c/3))
            q+=500*cw*(1e5-500*(j+x))*np.dot(jj,jj)
        J+=500*(a+d/2+c/3)
    noiseless=rows['any-100-200']['bounds']['lo16']/EI
    end=rows['equal-99-200']['bounds']['lo16']/EI
    same=rows['equal-99-40']['bounds']['lo16']/EI
    out=dict(mass_kg=mass,moment=moment,chi=float(chi),tidal_integral=float(w@np.linalg.norm(e,axis=1)*1e-39),
             free_shift_m=float(z*diameter),new_contacts=float(z/(2*math.pi)),net_contacts=float(q*5e-89),
             eta=eta,optimal_durations_s=list(map(int,500*np.array(record['mix'][0]['lengths']))),
             lossless_gain=2*chi*noiseless,local_sd_one=1/(2*chi*noiseless),noisy_gain=2*chi*eta,
             independent_noisy_trials=1/(2*chi*eta)**2,one_readout_gain=2*chi*end,
             over_single=(eta/end)**2,over_equal_five=(eta/same)**2,
             background_leak=float(np.linalg.norm(w@g)),delay_year=2.53e20/299792458/31557600)
    assert 6.48280<out['over_single']<6.48282 and 1.009<out['over_equal_five']<1.010
    (data/'receiver.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
    print(out)
    figure(rows,t,b,g)

if __name__=='__main__':main()


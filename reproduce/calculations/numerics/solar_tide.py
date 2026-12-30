"""Reconstruct the leading radiative tide from a nine-body approximation.
Use the DE440s SPK specified in README. Each evaluation is an instantaneous
Newtonian reconstruction from positions and velocities, not a 4th finite
difference of a full relativistic ephemeris. Units SI unless noted.
"""
from pathlib import Path
import hashlib
import json
import math
import numpy as np
from jplephem.spk import SPK

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / 'results'
J2000 = 2451545.0
SHA = "c1c7feeab882263fc493a9d5a5b2ddd71b54826cdf65d8d17a76126b260a49f2"
C = 299792458.
D = 2.53e20
AU = 149597870700.
YEAR = 31557600.
GM = np.array([1.32712440041279419e20,22031.868551e9,324858.592e9,
    (398600.435507+4902.800118)*1e9,42828.375816e9,126712764.1e9,
    37940584.8418e9,5794556.4e9,6836527.10058e9])
TBH = 4.30e6 * GM[0] / C**3
NAMES = ['Sun','Mercury','Venus','Earth-Moon','Mars','Jupiter','Saturn','Uranus','Neptune']
RA = math.radians((17+45/60+40.032863/3600)*15)
DEC = -math.radians(29+28.24260/3600)
P = np.array([-math.sin(RA),math.cos(RA),0.])
Q = np.array([-math.cos(RA)*math.sin(DEC),-math.sin(RA)*math.sin(DEC),math.cos(DEC)])
BASIS = P + 1j*Q
I = np.eye(2)

def kernel(path=None):
    import os
    p = Path(path or os.environ.get("DE440S", ROOT / "de440s.bsp"))
    with p.open("rb") as h:
        assert hashlib.file_digest(h,'sha256').hexdigest() == SHA, "wrong SPK"
    return SPK.open(str(p))

def center(z,m=GM):
    return z - np.average(z,axis=0,weights=m)

def states(e,t):
    y=np.array([e[0,i].compute_and_differentiate(J2000,t/86400.) for i in (10,*range(1,9))])
    return center(y[:,0]*1e3),center(y[:,1]*(1e3/86400.))

def derivatives(pos,vel,m=GM):
    def diff(x):
        return x[None,:,:]-x[:,None,:]
    def dot(d,w):
        return (d*w).sum(axis=-1)
    d,w=diff(pos),diff(vel)
    r2=dot(d,d)
    np.fill_diagonal(r2,np.inf)
    f=m[None,:]/(r2**1.5)
    def sumf(y):
        return (f[:,:,None]*y).sum(axis=1)
    a=sumf(d)
    da=diff(a)
    alpha=(dot(d,w)/r2)[:,:,None]
    beta=((dot(w,w)+dot(d,da))/r2)[:,:,None]
    jerk=sumf(w-3*alpha*d)
    snap=sumf(da-6*alpha*w+(15*alpha**2-3*beta)*d)
    return a,jerk,snap

def terms(pos,vel,m=GM,basis=BASIS):
    xyz=(pos,vel,*derivatives(pos,vel,m))
    z,v,a,j,s=[x@basis for x in xyz]
    return 2*m*(v*v+z*a)/(C**4*D),m*(z*s+4*v*j+3*a*a)/(C**4*D)

def strain_tide(e,t=0):
    h,f=terms(*states(e,t))
    return h.sum(),f.sum()

def tensor(f):
    return np.array([[f.real,f.imag],[f.imag,-f.real]])

def recurrence(x,v,m=GM):
    """Independent fourth-order time series. Use pair differences to evaluate
    the barycentric quadrupole, and a binomial series for inverse cubed radii.
    p[k] contains Taylor coefficients, including 1/k!.
    """
    p=[x,v]
    for n in range(3):
        z=np.zeros_like(x)
        for i in range(len(m)):
            for j in range(i):
                d=[u[j]-u[i] for u in p]
                r=[sum(d[k]@d[b-k] for k in range(b+1)) for b in range(n+1)]
                b=[r[0]**-1.5]
                for k in range(1,n+1):
                    # r(t) b'(t) = -3 r'(t) b(t)/2
                    b.append(sum(((-1.5+1)*h-k)*r[h]*b[k-h] for h in range(1,k+1))/(k*r[0]))
                an=sum(d[k]*b[n-k] for k in range(n+1))
                z[i]+=m[j]*an
                z[j]-=m[i]*an
        p.append(z/((n+2)*(n+1)))
    def coef(n):
        a=0j
        for i in range(len(m)):
            for j in range(i):
                d=[(u[j]-u[i])@BASIS for u in p]
                a+=m[i]*m[j]*sum(d[k]*d[n-k] for k in range(n+1))
        return math.factorial(n)*a/(m.sum()*C**4*D)
    return coef(2),coef(4)/2

def pair(z):
    return [float(z.real),float(z.imag)]

def audit(e):
    x,v=states(e,0)
    hs,fs=terms(x,v)
    h,f=hs.sum(),fs.sum()
    err=[]
    for t in [0.,1.e5,86400.*91.2,YEAR*3.2]:
        hh,ff=strain_tide(e,t)
        hr,fr=recurrence(*states(e,t))
        err.append([abs(hh-hr)/abs(hh),abs(ff-fr)/abs(ff)])
    assert np.max(err)<5e-13
    # Face-on circular two-body test, oriented in the P,Q plane
    m=GM[[0,3]]
    w=math.sqrt(m.sum()/AU**3)
    r=np.array([-m[1],m[0]])/m.sum()*AU
    hc,fc=terms(r[:,None]*P,(w*r)[:,None]*Q,m)
    H=4*m[0]*m[1]/(AU*C**4*D)
    assert abs(hc.sum()/H+1)<2e-14 and abs(fc.sum()/(2*w*w*H)-1)<2e-14
    # Freeze full positions and velocities and remove a single system,
    # recentring the remaining systems. This is a model comparison.
    deletion={}
    for i,name in enumerate(NAMES[1:],start=1):
        k=np.arange(9)!=i
        sub=GM[k]
        ha,fa=terms(center(x[k],sub),center(v[k],sub),sub)
        deletion[name]=[float(abs(h-ha.sum())),float(abs(f-fa.sum()))]
    return dict(strain=pair(h),tidal_s2=pair(f),h_norm=float(abs(h)),F_norm=float(abs(f)),
                distance_m=D,flight_yr=D/C/YEAR,tg_s=float(TBH),spk_sha256=SHA,
                independent_max_relative_error=np.max(err,axis=0).tolist(),
                J2000_abs_differences_without_system=deletion,
                circular_face_on_EMB=dict(h=H,F=2*w*w*H,Hz=w/math.pi),
                body_terms={n:[*pair(hi),*pair(fi)] for n,hi,fi in zip(NAMES,hs,fs)})
if __name__=='__main__':
    DATA.mkdir(exist_ok=True)
    with kernel() as e:
        out=audit(e)
    (DATA/'source.json').write_text(json.dumps(out,indent=2)+'\n')
    print({k:v for k,v in out.items() if k!='body_terms'})

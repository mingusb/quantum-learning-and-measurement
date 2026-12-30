"""Resolve selected satellite systems in a hierarchical radiation model.

All moon inputs are uncorrected Horizons vectors relative to each planet
in ICRF at 900-second TDB intervals. For the Solar System and for each
subsystem we re-center the mass dipole separately. Include the plane-wave
path-length correction n.r/c from each subsystem's centre. This is not an
all-multipole solution. Planet spins, direct deformations and source multipoles
beyond mass quadrupoles are omitted. Intrinsic moon motion uses Horizons
velocities. A point-mass reconstruction supplies a separate check.
"""
import csv
import json
from pathlib import Path
import math
import numpy as np
from scipy.interpolate import make_interp_spline
from solar_tide import (ROOT,DATA,GM,NAMES,P,Q,BASIS,C,D,YEAR,AU,TBH,
                        kernel,states,terms,center,pair)
G=6.67430e-11
ME=5.9722e24
SEP=1.e8
N=np.cross(P,Q)
TMAX=1.e5

def binary(total=10.,sep=SEP):
    """Two equal bodies, circular gravitational orbit, face-on.
    total is the entire cloud in Earth mass units, sep is centre to centre.
    """
    gm=total*ME*G
    omega=math.sqrt(gm/sep**3)
    h=gm**2/(C**4*sep*D)
    return dict(total_earth=total,separation_m=sep,each_kg=total*ME/2,
       orbital_rate=omega,period_wave_h=math.pi/omega/3600,tip_speed_m_s=omega*sep/2,
       strain=h,F_s2=2*h*omega**2)

def line(t,b):
    return b['F_s2']*np.exp(2j*b['orbital_rate']*np.asarray(t))

def free_response(t,b):
    u=2*b['orbital_rate']*t
    # Integral of (t-s) exp(i*2omega*s) from zero to t.
    if abs(u)<0.5:
        z=sum((1j*u)**k/math.factorial(k+2) for k in range(18))
        return b['F_s2']*t*t*z
    return .5*b['strain']*(2*np.sin(u/2)**2+1j*(u-np.sin(u)))

def load():
    records={}
    with open(ROOT/'inputs'/'moons.csv',newline='') as f:
        for row in csv.DictReader(f):
            idx=int(row['id'])
            system=records.setdefault(idx//100,{})
            item=system.setdefault(idx,[row['moon'],float(row['gm_km3_s2'])*1.e9,[]])
            item[2].append([float(row[c]) for c in ('t_s','x_km','y_km','z_km','vx_km_s','vy_km_s','vz_km_s')])
    assert sum(map(len,records.values()))==24
    return records

def sample_centres(e,t):
    # vectorized DE440s via the scalar interface
    xx,hh,ff,erase,allocation=[],[],[],[],[]
    keep=np.arange(9)!=3
    sub=GM[keep]
    for u in t:
        x,v=states(e,float(u))
        h,f=terms(x,v)
        xx.append(x@N/C)
        hh.append(h.sum())
        ff.append(f.sum())
        _,f8=terms(center(x[keep],sub),center(v[keep],sub),sub)
        erase.append(f.sum()-f8.sum())
        allocation.append(f[3]*sum(GM)/sum(sub))
    return tuple(map(np.array,[xx,hh,ff,erase,allocation]))

def internal(system,idx,t,k=9,stride=1,drop=None):
    # Local barycentric decomposition. Assign all unmodelled residual
    # system mass to the central planet. Times in seconds from JD2451545.
    items=[v for u,v in system.items() if u!=drop]
    A=np.array([item[2] for item in items]).transpose(1,0,2)[::stride]
    tt=A[:,0,0]
    assert min(t)>min(tt) and max(t)<max(tt)
    gm=np.array([v[1] for v in items])
    mass=np.r_[GM[idx]-sum(gm),gm]
    X=A[:,:,1:]*1e3
    X=np.concatenate((np.zeros_like(X[:,:1]),X),axis=1)
    X-=np.average(X,axis=1,weights=mass)[:,None,:]
    s=make_interp_spline(tt,X,k=k,axis=0)
    xv=s(t)
    z=xv[:,:,:3]@BASIS
    v=xv[:,:,3:]@BASIS
    acc,jerk,snap=(s(t,nu=q)[:,:,3:]@BASIS for q in (1,2,3))
    h=2*((v*v+z*acc)@mass)/(C**4*D)
    f=((z*snap+4*v*jerk+3*acc*acc)@mass)/(C**4*D)
    def newtonian(j):
        a,b=terms(xv[j,:,:3],xv[j,:,3:],mass)
        return a.sum(),b.sum()
    return h,f,newtonian

def rms(x):
    return float(np.sqrt(np.mean(abs(x)**2)))

def calculate(e,dt=250):
    t=np.arange(0,TMAX+dt*.1,dt)
    delay,h0,f0,erase,allocation=sample_centres(e,t)
    hh=h0.copy()
    ff=f0.copy()
    report={}
    fpoint=f0.copy()
    fdense=f0.copy()
    for idx,system in load().items():
        times=t+delay[:,idx]
        h,f,newt=internal(system,idx,times)
        pn=np.array([newt(j)[1] for j in range(len(t))])
        h2,f2,_=internal(system,idx,times,k=7,stride=2)
        if idx==3:
            lunar=f.copy()
        hh+=h
        ff+=f
        fpoint+=pn
        fdense+=f2
        d=dict(delay_s=delay[0,idx],moons=[v[0] for v in system.values()],
               h0=pair(h[0]),f0=pair(f[0]),f_rms=rms(f),
               diff_rms_point=rms(pn-f),diff_rms_interp=rms(f2-f))
        if idx==5:
            _,f_no_io,_=internal(system,idx,times,drop=501)
            d['without_Io_rms']=rms(f_no_io)
            d['Io_difference_rms']=rms(f-f_no_io)
        report[NAMES[idx]]=d
    report.update(earth_delete0=pair(erase[0]),earth_allocate0=pair(allocation[0]),
          earth_orbit_rms=rms(erase),earth_with_moon_rms=rms(erase+lunar),
          assign_difference=rms(erase-allocation)/rms(erase),h0=pair(hh[0]),f0=pair(ff[0]),absf0=abs(ff[0]),
          rms_resolved=rms(ff),rms_planet=rms(f0),max_resolved_grid=float(max(abs(ff))),
          min_resolved_grid=float(min(abs(ff))),norm_diff_point=rms(fpoint-ff)/rms(ff),
          norm_diff_half_cadence=rms(fdense-ff)/rms(ff),samples=len(t),dt_s=dt)
    assert report['norm_diff_half_cadence']<5.e-4
    assert report['norm_diff_point']<.1
    rows=[t,h0.real,h0.imag,f0.real,f0.imag,hh.real,hh.imag,ff.real,ff.imag,
          fpoint.real,fpoint.imag,fdense.real,fdense.imag,erase.real,erase.imag,
          lunar.real,lunar.imag,allocation.real,allocation.imag]
    return report,np.stack(rows,axis=1)

def main():
    DATA.mkdir(exist_ok=True)
    with kernel() as e:
        report,arr=calculate(e)
    np.savetxt(DATA/'field.csv',arr,delimiter=',',fmt='%.17g',
            header='t,planet_hp,planet_hx,planet_Fp,planet_Fx,res_hp,res_hx,res_Fp,res_Fx,point_Fp,point_Fx,coarse_Fp,coarse_Fx,emb_Fp,emb_Fx,moon_Fp,moon_Fx,assign_Fp,assign_Fx',comments='')
    (DATA/'resolved.json').write_text(json.dumps(report,indent=2)+'\n')
    print({k:v for k,v in report.items() if k=='Jupiter' or not isinstance(v,dict)})
    for m in (1.3,2.,10.):
        b=binary(m)
        print(m,b['F_s2'],abs(free_response(TMAX,b))*1.5e-6)
if __name__=='__main__':
    main()

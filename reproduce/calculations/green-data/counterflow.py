"""A controlled collision and two scattering controls in the Kerr metric.

Requires torch and the pinned trajectory library in third_party. This is a
test of conditional fates. It has no incident tide or dust collision solver.
"""
import csv, math, json, hashlib
from pathlib import Path
import numpy as np
from scipy.integrate import quad,solve_ivp
import torch
from lrt.kerr import geometry as g
from locations import data
A=.7; R0=3800.; J=6.; V=1.e-6; H=1+math.sqrt(1-A*A)
DAY=4.30e6*1.32712440041279419e20/299792458.**3/86400.
MHASH='395a1d75404b79b0218b2904d2fcfef2763cf8769eba6f26108df9b393e46952'

def t(x):return torch.tensor(x,dtype=torch.float64,device='cpu')
def potential(r,e,l,q):
    return ((e**2-1)*r**4+2*r**3+(A*A*(e**2-1)-l*l-q)*r*r+
            2*r*((l-A*e)**2+q)-A*A*q)
def roots(l):
    d=math.sqrt(l**4-16*(l-A)**2)
    return (l*l-d)/4,(l*l+d)/4

def prepare():
    a=t(A)
    ls=t([J,-J])
    pr=-torch.sqrt(potential(R0,1.,ls,0.))/(R0*R0-2*R0+A*A)
    st,eng=g.from_bl(a,t([R0]*2),t([math.pi/2]*2),t([0.]*2),pr,t([0.]*2),ls)
    st[:,3]=0;st[:,6]=0
    assert (eng-1).abs().max()<1.e-14
    eng=t([1.,1.])
    assert (st[1,:4]==st[0,:4]).all()
    q=st[0,1:4];p=st[:,4:].mean(0)
    gamma=float((-g.hamiltonian2(q,p,t(1.),a)).sqrt())
    e0=1/gamma
    assert e0<1 and e0*e0>1-1/(2*R0)
    cm=st[0].clone()
    cm[4:]=p/gamma
    w=1/math.sqrt(1-V*V)
    daughters=cm.repeat(2,1)
    daughters[:,4:]*=w
    daughters[:,6]+=t([1.,-1.])*w*V
    # Each incoming mass is 1. The merged invariant mass is 2 gamma,
    # divided into equal daughters of mass gamma/w.
    dmass=gamma/w
    final_E=t([w*e0]*2)
    gap=torch.cat(((st[:,4:].sum(0)-dmass*daughters[:,4:].sum(0)),
                   (eng.sum()-dmass*final_E.sum()).reshape(1)))
    assert gap.abs().max()<5.e-15
    info=dict(gamma=gamma,E_merged=e0,E_fragment=w*e0,Q_fragment=(R0*w*V)**2,
        daughter_rest_mass=dmass,relative_speed_kms=math.sqrt(1-(2*gamma**2-1)**(-2))*299792.458,
        momentum_residual=float(gap.abs().max()))
    return torch.cat((st,cm[None],daughters)),torch.cat((eng,t([e0]),final_E)),info

def reference(inf):
    e=inf['E_merged']; d=inf['E_fragment'];q=inf['Q_fragment']
    def scatter(l):
        s,b=roots(l)
        return 2*quad(lambda x: math.sqrt(2)*(x*x+b)**1.5/math.sqrt(x*x+b-s),
                    0,math.sqrt(R0-b),epsabs=1.e-9,epsrel=5.e-13)[0]
    tm=quad(lambda r:r*r/math.sqrt(potential(r,e,0.,0.)),H,R0,epsabs=1.e-9,epsrel=5.e-13)[0]
    def rhs(r,y):
        z,w,tau=y
        k=A*A*(1-d*d)
        return np.array([w,-(q+k)*z+2*k*z**3,r*r+A*A*z*z])/(-math.sqrt(potential(r,d,0.,q)))
    sol=solve_ivp(rhs,(R0,H),(0.,math.sqrt(q),0.),method='DOP853',
             rtol=7e-14,atol=[1e-16,1e-16,1e-11])
    assert sol.success
    td=sol.y[-1,-1]
    return np.array([scatter(J),scatter(-J),tm,td,td])

def simulate(fraction,ref,save=False):
    st,E,info=prepare()
    a=t(A); time=t([0.]*5); done=torch.zeros(5,dtype=torch.bool)
    times=t([0.]*5);errors=t([0.,0.,0.])
    ell=t([J,-J,0.,0.,0.]);qs=t([0.,0.,0.,info['Q_fragment'],info['Q_fragment']])
    peri=t([0.,0.])
    sign=t([1.,1.,-1.,-1.,-1.]);bound=t([R0,R0,H,H,H])
    def radii(y):return g.radius(y[:,1:4],a)
    def vels(y):
        rr=radii(y)
        return ((y[:,1:3]*g.rhs(y,E,a)[:,1:3]).sum(1)/rr)
    def reached(y):
        return sign*(radii(y)-bound)>=0
    def update_errors(y):
        h=(g.hamiltonian2(y[:,1:4],y[:,4:],E,a)+1).abs().max()
        x,u,z,px,py,pz=y[:,1:].T
        L=x*py-u*px
        r=radii(y)
        co=z/r;si=(1-co**2).sqrt()
        pth=co*(x*px+u*py)/si-r*si*pz
        q=pth**2+co**2*(A*A*(1-E**2)+L**2/(si**2))
        return torch.stack((h,(L-ell).abs().max(),(q-qs).abs().max()))
    rows=[]; n=0
    def log():
        if save:
            for j,(u,r) in enumerate(zip(time.tolist(),radii(st).tolist())):
                if not done[j]: rows.append([j,u,r])
    log()
    while not done.all():
        n+=1
        assert n<35000
        step=fraction*radii(st)**1.5*(~done)
        y=g.advance(st,E,a,step)
        turn=(peri==0)&(vels(y)[:2]>0)
        if turn.any():
            lo=step*0;hi=step
            for _ in range(47):
                mid=(lo+hi)/2
                after=vels(g.advance(st,E,a,mid))>0
                hi,lo=torch.where(after,mid,hi),torch.where(after,lo,mid)
            peri[turn]=radii(g.advance(st,E,a,hi))[:2][turn]
        final=reached(y)&(~done)
        if final.any():
            lo=step*0;hi=step
            for _ in range(47):
                mid=(lo+hi)/2
                after=reached(g.advance(st,E,a,mid))
                hi,lo=torch.where(after,mid,hi),torch.where(after,lo,mid)
            step=torch.where(final,hi,step)
            y=g.advance(st,E,a,step)
        st=y;time+=step
        log()
        times[final]=time[final];done|=final
        errors=torch.maximum(errors,update_errors(st))
    assert (radii(g.advance(st,E,a,1.e-3))[2:]<H).all()
    assert (vels(st)[:2]>0).all()
    true=np.array([roots(l)[1] for l in [J,-J]])
    if save:
        with (data/'counterflow.csv').open('w',encoding='utf8',newline='') as f:
            w=csv.writer(f);w.writerow(['branch','proper_time_M','radius_M']);w.writerows(rows)
    return dict(fraction=fraction,steps=n,periapsis=peri.tolist(),times_M=times.tolist(),
                 max_turn_abs=float(np.max(abs(peri.numpy()-true))),
                 max_rel_time=float(np.max(abs(times.numpy()/ref-1))),max_H_L_Q=errors.tolist())

def main():
    raw=Path(g.__file__).read_bytes()
    assert MHASH in [hashlib.sha256(x).hexdigest() for x in [raw,raw.replace(b'\r\n',b'\n')]]
    torch.set_num_threads(1)
    _,_,info=prepare()
    ref=reference(info)
    print(info,ref,ref*DAY,flush=True)
    runs=[]
    for f in [.02,.01,.005,.0025]:
        q=simulate(f,ref,save=(f==.0025))
        print(q,flush=True);runs.append(q)
    assert q['max_rel_time']<1.e-7 and q['max_turn_abs']<1.e-7 and max(q['max_H_L_Q'])<1.e-7
    result=dict(initial=info,r_turn=[roots(l)[1] for l in [J,-J]],reference_M=ref.tolist(),
        reference_days=(DAY*ref).tolist(),convergence=runs,parameters=dict(a=A,r0=R0,L=J,beta=V),
        torch=torch.__version__,solver_sha256=MHASH)
    (data/'counterflow.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')

if __name__=='__main__':main()


"""Independent checks of four-path Gaussian spectroscopy and the two-batch allocation.

The occupation-vector calculation is a finite numerical truncation only.
The allocation trial records only coefficient errors before the physical fit.
"""
import math, csv, json, itertools
import numpy as np
from locations import data

def integral(omega):
    return np.exp(1j*omega/2)*np.sinc(omega/(2*np.pi))

def quadratures(v,omega,n):
    one=integral(omega+np.pi*n)
    two=integral(omega-np.pi*n)
    return v*(one+two)/2, v*(one-two)/(2j)

def fock_trials(rng):
    M=4; depth=10; lam=.235
    occ=np.array([p for p in itertools.product(range(depth+1),repeat=M) if sum(p)<=depth])
    fact=np.array([math.sqrt(math.prod(math.factorial(int(j)) for j in v)) for v in occ])
    omega=np.array([-17.21,-.68,6.12,25.3])
    spec=rng.normal(size=(2,M))+1j*rng.normal(size=(2,M))
    spec/=np.linalg.norm(spec)
    def vec(u,phase):
        a=-1j*u
        return (np.exp(1j*phase-np.vdot(a,a).real/2)*
                np.prod(np.power(a[None,:],occ),axis=1)/fact)
    def prob(a):return np.vdot(a,a).real
    err=error_e=error_o=error_q=error_p=0.
    cases=0
    for n in range(-32,33):
        x=[quadratures(lam*v,omega,n) for v in spec]
        # Unknown signed-path phase common to both parity measurements.
        phases=rng.uniform(-np.pi,np.pi,(2,2))
        paths=np.array([[[vec(a,t),vec(-a,t)] for a,t in zip(v,phi)] for v,phi in zip(x,phases)])
        def read(a,b):
            p,i=a;q,j=b
            uv=x[p][i];vv=x[q][j]
            odd_sum=[]
            # The output superposition has amplitude 1/2 on each signed path.
            vals=[]
            for parity in [1,-1]:
                f=(paths[p,i,0]+parity*paths[p,i,1])/(2*math.sqrt(2))
                g=(paths[q,j,0]+parity*paths[q,j,1])/(2*math.sqrt(2))
                part=[]
                for phase in [1,-1j]:
                    plus=prob((f+phase*g)/math.sqrt(2))
                    minus=prob((f-phase*g)/math.sqrt(2))
                    assert 0<=plus<=1.00000001 and 0<=minus<=1.00000001
                    if parity==-1:odd_sum.append(plus+minus)
                    part.append(plus-minus)
                vals.append(part[0]+1j*part[1])
            E,O=vals
            A=np.vdot(uv,uv).real;B=np.vdot(vv,vv).real
            c=np.vdot(uv,vv)
            phase=np.exp(1j*(phases[q,j]-phases[p,i])-(A+B)/2)
            calc=np.arctanh(O/E)
            errors=(abs(calc-c),abs(E-phase*np.cosh(c)),abs(O-phase*np.sinh(c)),
                  max(abs(t+(.25*np.expm1(-2*A)+.25*np.expm1(-2*B))) for t in odd_sum))
            return calc,errors
        for p,q in itertools.product(range(2),repeat=2):
            z=0j
            for i,j in itertools.product(range(2),repeat=2):
                calc,(a,b,c,d)=read((p,i),(q,j))
                err=max(err,a);error_e=max(error_e,b);error_o=max(error_o,c);error_p=max(error_p,d)
                z+=(1j)**i*(-1j)**j*calc/lam**2
                cases+=1
            truth=np.sum(np.conj(spec[p])*spec[q]*np.sinc((omega-np.pi*n)/(2*np.pi))**2)
            error_q=max(error_q,abs(z-truth))
    assert max(err,error_e,error_o,error_p,error_q)<2e-13
    return dict(cases=cases,matrix_entries=cases//4,coefficients=len(occ),max_path_error=float(err),
           max_even=float(error_e),max_odd=float(error_o),max_pilot=float(error_p),max_Q=float(error_q))

def allocation(rng,s,d,reps):
    sigma=min(s,1.)
    L=2**math.ceil(-math.log2(d)/sigma)
    k=np.arange(0,2*L)
    B=(2**np.floor(np.log2(np.maximum(k,1)))).astype(np.int64)
    n=np.ceil((1/d**2)*B**(-sigma-.25)+np.sqrt(L/B)/d).astype(np.int64)
    # Frequency placement and amount of variance change at every target accuracy.
    freq=np.array([0.,4.33,-16.7, np.pi*int(1.125*L)])
    mass=np.array([.3,.24,.16,.3])/(1+np.abs(freq)**s)
    assert abs(np.sum((1+abs(freq)**s)*mass)-1)<1e-10
    lam=.25
    u,v=quadratures(lam*np.sqrt(mass),freq,k[:,None])
    A=np.sum(abs(u)**2,axis=1);C=np.sum(abs(v)**2,axis=1)
    c=np.sum(np.conj(u)*v,axis=1)
    qa=-.5*np.expm1(-2*A);qb=-.5*np.expm1(-2*C)
    # Give the time-ordering phase independent values at the resolved frequencies.
    phase=np.exp(1j*rng.uniform(-np.pi,np.pi,k.size)-(A+C)/2)
    E=phase*np.cosh(c);O=phase*np.sinh(c)
    p=(qa+qb)/2
    # One pilot setting selected at random and ten independent binary readout settings.
    X=rng.binomial(n,p,(reps,len(n)))
    obs=n+np.ceil(X*B**(1+sigma)).astype(np.int64)
    cost=(n+10*obs).sum(axis=1)
    def average(pr):
        assert pr.min()>-1e-12 and pr.max()<1+1e-12
        return rng.binomial(obs,pr.clip(0,1))/obs
    def decode_norm(pr): return -.5*np.log1p(-2*average(pr).clip(0,.2))
    def decode(x,prob):
        result=0.
        for idx,val in enumerate([x.real,x.imag]):
            m=(prob+val)/2
            n0=(prob-val)/2
            result=result+(1j)**idx*(average(m)-average(n0))
        return result
    AA=decode_norm(qa);CC=decode_norm(qb)
    EE=decode(E,1-p);OO=decode(O,p)
    r=OO/np.where(abs(EE)>=.5,EE,1.)
    r[(abs(r)>.5)|(abs(EE)<.5)]=0
    cc=np.arctanh(r)
    err=np.zeros(reps)
    for sg in (1,-1):
        target=(A+C+2*sg*c.imag)/lam**2
        truth=np.sinc((freq[None,:]-np.pi*sg*k[:,None])/(2*np.pi))**2@mass
        assert max(abs(target-truth))<2e-13
        calc=(AA+CC+2*sg*cc.imag)/lam**2
        take=0 if sg==1 else 1
        err+=((calc[:,take:]-truth[take:])**4).sum(axis=1)
    return [s,d,L,reps,np.median(cost),np.quantile(cost,.95),
           max(d**(-2),d**(-1-1/s)),np.median(err**.25),np.mean(err)**.25]

if __name__=='__main__':
    rng=np.random.default_rng(519372)
    ans=fock_trials(rng)
    print(ans,flush=True)
    rows=[allocation(rng,s,2.**(-p),64) for s in [.5, .75,1.,2.] for p in range(2,7)]
    with (data/'field_allocation.csv').open('w',newline='',encoding='utf8') as h:
        w=csv.writer(h)
        w.writerow(['s','delta','L','repeats','median_calls','p95_calls','asymptotic_scale',
                    'median_l4_error_measured_modes','fourth_mean_l4_error_measured_modes'])
        w.writerows(rows)
    ans.update(allocation_runs=len(rows)*64,allocation_cases=len(rows))
    (data/'fields.json').write_text(json.dumps(ans,indent=2)+'\n',encoding='utf8')
    print(rows[0],rows[4],rows[-1])


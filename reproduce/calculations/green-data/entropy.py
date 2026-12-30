"""Checks of the averaged relative entropy for polynomials with boundary zeros.

The two independent methods integrate the log probability of a successful
Ramsey test. The endpoint with zero acceptance is intentionally included.
"""
from locations import data
import csv,json,math
from scipy.integrate import quad
import mpmath as mp
import numpy as np

def response(a,b,y):
    # P = (1,0) under the target, using a superposition with weights a,b.
    # <psi|psi(z)> = a + b z^n with y = n alpha.
    x=max(a,b)
    ratio=min(a,b)/x
    def G(v):
        return mp.im(mp.polylog(2,-mp.mpf(ratio)*mp.exp(1j*v)))
    return float(-2*mp.log(x)+(2/y)*(G(4*y)-G(3*y)))

def direct(a,b,y):
    # Split exactly at all odd multiples, and integrate 2 log(t) analytically.
    lo,hi=3*y,4*y
    val=0.
    for k in range(int(lo/(2*math.pi))-1,int(hi/(2*math.pi))+2):
        t=(2*k+1)*math.pi
        x=max(-math.pi,lo-t)
        z=min(math.pi,hi-t)
        if x>=z:continue
        if a==b:
            def F(v):return 2*v*(math.log(abs(v)/2)-1) if v else 0.
            val-=F(z)-F(x)
            g=lambda v:-2*math.log(math.sin(v/2)/(v/2)) if v else 0.
        else:
            g=lambda v:-math.log((a-b)**2+4*a*b*math.sin(v/2)**2)
        val+=quad(g,x,z,epsabs=1.e-12,epsrel=2.e-13)[0]
    return val/y

def verify():
    mp.mp.dps=52
    out=[]
    # Rational spectral weights. Use integer pairs to keep the total exactly 1.
    for i in (1,4,8,11,15):
        a,b=1-i/16,i/16
        # Exact analytic frequencies use mp.pi including zeros at endpoints.
        Y=[(int(k)*2+1)*mp.pi/j for k in (0,1,5,20,80) for j in (3,3.5,4)]
        Y.extend(mp.mpf(2)**p for p in range(-4,9))
        for y in Y:
            f=response(a,b,y)
            g=direct(a,b,float(y))
            # |(U^n-1)psi|^2 <= n^2 |z-1|^2 b, so K alpha^2 <= b*y^2.
            out.append([a,b,float(y),f,g,abs(f-g),f/(b*float(y)**2)])
    # A continuum of two-stage decisions, second length conditional on the first bit.
    chain=0.
    for first in range(1,10):
        for v in np.linspace(.001,.91,53):
            def probs(j,t):
                u=.37 if j==1 else .59
                q=.5+.41*math.cos(v*t+u)
                return np.array([q,1-q])
            def kl(p,q):return (p*np.log(p/q)).sum()
            p,q=probs(1,0),probs(1,first)
            r=[probs(2,0),probs(2,0)]
            s=[probs(2,first+1),probs(2,2*first)]
            k=kl(p,q)+sum(w*kl(a_,b_) for w,a_,b_ in zip(p,r,s))
            pfull=np.r_[p[0]*r[0],p[1]*r[1]]
            qfull=np.r_[q[0]*s[0],q[1]*s[1]]
            chain=max(chain,abs(k-kl(pfull,qfull)))
    err=max(z[-2] for z in out)
    assert err<2e-11 and chain<5e-14 and min(z[3] for z in out)>0
    with (data/'entropy.csv').open('w',newline='',encoding='utf-8') as h:
        w=csv.writer(h)
        w.writerow(['a','b','n_alpha','dilog','quadrature','difference','ratio_to_upper_scale'])
        w.writerows(out)
    rep=dict(integrals=len(out),max_abs_error=err,feedback_trials=9*53,max_chain_error=float(chain),
               boundary_zero_cases=15)
    (data/'entropy.json').write_text(json.dumps(rep,indent=2)+'\n',encoding='utf-8')
    print(rep)

if __name__=='__main__':verify()


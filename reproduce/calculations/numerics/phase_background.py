"""Calibrated Earth response after rejecting deterministic tidal backgrounds.

The input is precisely the finite Simpson design in field.csv. The optimizer
proposes two small certificates. They are then checked with rational arithmetic,
including exact removal of residual projections and square-root enclosures.
No continuum interpolation or astronomical error bound is asserted.
"""
from pathlib import Path
import math,json,csv
from fractions import Fraction as Q

DATA=Path(__file__).resolve().parents[1]/'results'
TESTS={
    'known':(),
    'foreground':('other',),
    'offset':('dc',),
    'drift':('dc','linear'),
    'combined':('dc','linear','other'),
    'curvature':('dc','linear','quadratic','other')
}
def inputs(n):
    with (DATA/'field.csv').open() as f:
        rec=list(csv.DictReader(f))
    assert (len(rec)-1)%n==0 and n%2==0
    rec=rec[::(len(rec)-1)//n]
    w=[]; earth=[]; terms={z:[] for z in ['dc','linear','quadratic','other']}
    for j,r in enumerate(rec):
        u=Q(2*j,n)-1
        assert Q(r['t'])==Q(100000*j,n)
        e=[(Q(r['emb_F'+c])+Q(r['moon_F'+c]))*10**44 for c in 'px']
        o=[(Q(r['res_F'+c])*10**44-e[t])/1000 for t,c in enumerate('px')]
        earth.append(e)
        w.append(Q(1 if j in (0,n) else 4 if j%2 else 2,3*n))
        for name,v in [('dc',Q(1)),('linear',u),('quadratic',u*u)]:
            terms[name].append([v,Q(0)])
        terms['other'].append(o)
    assert sum(w)==1
    return w,earth,terms

def columns(names,terms):
    basis=[]
    for name in names:
        arr=terms[name]
        basis.extend([arr,[[-b,a] for a,b in arr]])
    return basis
def solveexact(A,y):
    # Full pivot columns are unnecessary for the rational positive definite Gram.
    N=len(y)
    M=[list(r)+[v] for r,v in zip(A,y)]
    for i in range(N):
        d=M[i][i]
        assert d
        M[i]=[v/d for v in M[i]]
        for j in range(N):
            if j==i:continue
            b=M[j][i]
            M[j]=[x-b*r for x,r in zip(M[j],M[i])]
    return [r[-1] for r in M]

def dot(u,v,w):
    return sum(c*(a*x+b*y) for (a,b),(x,y),c in zip(u,v,w))
def diff(v,B,g):
    return [[a-sum(b[j][k]*x for b,x in zip(B,g))
             for k,a in enumerate(pair)] for j,pair in enumerate(v)]
def normhi(z):
    e=10**25
    a,b=z
    d=(a*a+b*b)*e*e
    return Q(math.isqrt(d.numerator//d.denominator)+1,e)

def verify(w,earth,B,witness):
    raw=[[Q(t,10**12) for t in v] for v in witness['direction']]
    beta=[Q(t,10**14) for t in witness['fit']]
    assert len(beta)==len(B) and len(raw)==len(earth) and all(len(v)==2 for v in raw)
    # Subtract the exact projection, then shrink until each disk condition holds.
    gram=[[dot(x,y,w) for y in B] for x in B]
    corr=solveexact(gram,[dot(x,raw,w) for x in B])
    g=diff(raw,B,corr)
    assert all(dot(x,g,w)==0 for x in B)
    scale=max(Q(1),max(map(normhi,g)))
    assert all(a*a+b*b<=scale*scale for a,b in g)
    lo=dot(earth,g,w)/scale
    hi=sum(t*normhi(z) for t,z in zip(w,diff(earth,B,beta)))
    assert 0<lo<=hi
    return lo,hi

def propose(w,earth,B):
    import os
    for key in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','RAYON_NUM_THREADS','OMP_NUM_THREADS'):
        os.environ[key]='1'
    import numpy as np
    import cvxpy as cp
    e=np.array(earth,float)
    weights=np.array(w,float)
    N=len(e)
    if not B:
        fit=np.zeros(0)
        a=e/np.linalg.norm(e,axis=1)[:,None]
    else:
        X=np.array(B,float).reshape(len(B),2*N).T
        LS=np.linalg.lstsq(X,e.reshape(-1),rcond=None)[0]
        b=e.reshape(-1)-X@LS
        sc=np.linalg.norm(b)/math.sqrt(N)
        b/=sc
        # Fit in residual units. Obtain the dual weights directly from the cones.
        z=cp.Variable(len(B))
        v=cp.Variable(N)
        c=cp.SOC(v,cp.reshape(b-X@z,(N,2),order='C'),axis=1)
        prob=cp.Problem(cp.Minimize(weights@v),[c])
        prob.solve(solver='CLARABEL',max_iter=300,tol_feas=1e-10,tol_gap_abs=1e-10,tol_gap_rel=1e-10)
        assert prob.status in ['optimal','optimal_inaccurate']
        fit=LS+sc*z.value
        a=-c.dual_value[1]/weights[:,None]
        assert abs(np.dot((b.reshape(N,2)*a).sum(axis=1),weights)-prob.value)<3e-6
    return {'direction':np.rint(a*1e12).astype(int).tolist(),
            'fit':np.rint(fit*1e14).astype(int).tolist()}

def bounds(n,calc,witness,verbose=False):
    w,earth,terms=inputs(n)
    report={}
    for key,names in TESTS.items():
        B=columns(names,terms)
        if calc:witness[key]=propose(w,earth,B)
        lo,hi=verify(w,earth,B,witness[key])
        if key=='known':z0,z1=lo,hi
        if verbose:print(n,key,'interval',float(lo/z1),float(hi/z0),'gap',float(hi/lo-1),flush=True)
        assert hi-lo<lo/Q(10000)
        # Endpoints with outward rounding independent of floating point.
        unit=10**15
        report[key]={'lo15':(unit*lo)//z1,'hi15':-((-unit*hi)//z0)}
    return report

def check(base):
    global DATA
    DATA=base/'results'
    allcases=json.loads((DATA/'phase_background.json').read_text(encoding='utf8'))
    for n in (100,200,400):
        d=allcases[str(n)]
        assert bounds(n,False,d['witness'])==d['bounds']
    print('18 background fits rigorously enclosed on the stored time grids.')

def main():
    obj={}
    for n in (100,200,400):
        witness={}
        intervals=bounds(n,True,witness,True)
        obj[n]=dict(witness=witness,bounds=intervals)
    (DATA/'phase_background.json').write_bytes((json.dumps(obj,separators=(',',':'))+'\n').encode())

if __name__=='__main__':main()


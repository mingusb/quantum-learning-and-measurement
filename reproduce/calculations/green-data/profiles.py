"""Find time schedules, orientations and estimator weights by supporting planes.

The results are independently certified by profile_check.py. Solver tolerances
do not enter those bounds. Use --all to regenerate the saved witnesses.
"""
import os
for key in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','RAYON_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[key]='1'
from profile_check import e_int, verify, check, WT, DEN, E_SCALE, PANELS, CTRL, EI
from locations import data
import sys,math,csv,json
import numpy as np
from scipy.optimize import linprog

def opt(A,cap,v,fixed):
    if fixed:
        edges=np.arange(0,len(A)+1,cap)
        assert edges[-1]==len(A)
        y=v**cap*A.reshape((-1,cap)).sum(axis=1)
        return np.linalg.norm(y),edges,y
    s=np.r_[0,A.cumsum()]
    powers=v**(2*np.arange(cap+1))
    prev=np.zeros(len(s),int)
    path=np.zeros(len(s))
    for j in range(1,len(s)):
        first=max(0,j-cap)
        val=path[first:j]+powers[j-first:0:-1]*(s[j]-s[first:j])**2
        a=val.argmax()
        prev[j]=a+first
        path[j]=val[a]
    u=[len(A)]
    while u[-1]:u.append(prev[u[-1]])
    edges=np.array(u[::-1])
    y=v**np.diff(edges)*np.diff(s[edges])
    return np.sqrt(path[-1]),edges,y

def solve(cap,discount=100,fixed=False):
    EI2=e_int()
    E=np.array(EI2,dtype=float)/float(E_SCALE)
    Center=E[len(E)//2].copy()
    Scale=.02
    T=(E-Center)/Scale
    w=np.array(WT)/DEN
    v=discount/100
    scale,_,_=opt(np.ones(PANELS)/PANELS,cap,v,fixed)
    planes=[]
    controls=[]
    def add(x,directions=None):
        dif=T-x
        d=np.linalg.norm(dif,axis=1)
        if directions is None:
            directions=dif/np.maximum(d[:,None],1e-16)
        else:d=np.ones_like(d)
        f,edges,y=opt((d*w).reshape((-1,3)).sum(axis=1),cap,v,fixed)
        lengths=np.diff(edges)
        c=np.repeat((y/f)*(v**lengths),3*lengths)
        h=c[:,None]*directions
        aw=h*w[:,None]/scale
        planes.append([-aw[:,0].sum(),-aw[:,1].sum(),(aw*T).sum()])
        controls.append((lengths,h))
        return f/scale
    for uv in [[0.,1.],[1.,0.],[0.,-1.],[-1.,0.]]:
        add([0.,0.],np.tile(uv,(len(w),1)))
    best=np.inf
    x=np.zeros(2)
    for itr in range(120):
        val=add(x)
        if val<best:best=val; choice=x.copy()
        P=np.array(planes)
        sol=linprog([0.,0.,1.],np.c_[P[:,:2],-np.ones(len(P))],-P[:,2],
            bounds=(None,None),method='highs-ds',options={'dual_feasibility_tolerance':1e-10,'primal_feasibility_tolerance':1e-10})
        if not sol.success:raise ValueError(sol)
        x=sol.x[:2]
        if best-sol.x[2] <= 2e-9*best:break
    mix=[]
    for j,p in enumerate(-sol.ineqlin.marginals):
        weight=round(float(p)*10**14)
        if weight<=0:continue
        lengths,h=controls[j]
        mix.append(dict(weight=weight,lengths=lengths.tolist(),h=np.rint(h*CTRL).astype(np.int64).tolist()))
    rec=dict(max=cap,v100=discount,fixed=fixed,fit=[int(round(float(a)*E_SCALE)) for a in Center+Scale*choice],mix=mix)
    r=rec['bounds']=verify(rec,EI2)
    print(('equal' if fixed else 'any'),discount,cap,itr+1,len(mix),r['lo16']/EI,r['hi16']/EI,r['hi16']/r['lo16']-1,flush=True)
    return rec

def build(full):
    ans={}
    for v in [100,99]:
        for cap in ([1,2,3,4,5,6,7,8,10,12,15,16,20,24,25,30,32,36,40,45,48,50,60,64,70,75,80,90,100,120,128,140,150,160,175,180,190,199,200] if full else [200,1,37,100,50,2,10]):
            ans[f'any-{v}-{cap}']=solve(cap,v)
            if PANELS%cap==0 and cap not in (1,):ans[f'equal-{v}-{cap}']=solve(cap,v,True)
    if not full:return
    assert all(r['bounds']['hi16']<=r['bounds']['lo16']*1.00001 for r in ans.values())
    (data/'profile_witness.json').write_text(json.dumps(ans,separators=(',',':'))+'\n',encoding='utf-8')
    check()
    with (data/'profile_intervals.csv').open('w',encoding='utf8',newline='') as h:
        w=csv.writer(h)
        w.writerow(['partition','visibility_per_panel','max_panels','max_seconds','lower_x_1e16','upper_x_1e16','number_settings'])
        for k,r in ans.items():
            w.writerow([k.split('-')[0],r['v100']/100,r['max'],500*r['max'],*r['bounds'].values(),len(r['mix'])])

if __name__=='__main__':build('--all' in sys.argv)


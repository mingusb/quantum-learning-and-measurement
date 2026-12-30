import math, numpy as np
from profile_check import e_int, E_SCALE
from scipy.optimize import root
v=.99
q=1-v*v
C=q/(v*v)
w=np.array([1.,4.,1.])[None,:,None]/6
X=np.array(e_int(),float).reshape(-1,3,2)/float(E_SCALE)
D=(w[:,:,0]*np.linalg.norm(X,axis=2)).sum()
center=np.einsum('ijd->d',w*X)/200
x=X-center
def distances(z):
    xz=x-z
    mag=np.linalg.norm(xz,axis=2)
    return (w[:,:,0]*mag).sum(axis=1),(w*xz/mag[:,:,None]).sum(axis=1)

def block(d,axis=None):
    # Derivative of log information vanishes at the chosen interrogation.
    # d must be positive.
    sq=np.sum(d*d,axis=axis)
    # Bisection over S = dot(d, b).
    lo=0.
    hi=d.sum(axis=axis)
    for _ in range(55 if axis is None else 42):
        s=(lo+hi)/2
        r=d/(C*(s if axis is None else s[:,None]))
        b=np.minimum(1.,2*r/(1+np.sqrt(np.maximum(0.,1-4*C*r*r))))
        change=(d*b).sum(axis=axis)>s
        lo=np.where(change,s,lo)
        hi=np.where(change,hi,s)
    S=(d*b).sum(axis=axis)
    P=np.prod(1+C*b*b,axis=axis)**(-.5)
    return S*P,b,P

def single(z,partition=(200,),full=False):
    d,m=distances(z)
    start=0
    g=np.zeros(2)
    total=0.
    witness=[]
    for n in partition:
        seq=slice(start,start+n)
        slope,b,p=block(d[seq])
        total+=slope**2
        g+=slope*p*(b@m[seq])
        if full:
            witness.append((b,p,slope))
        start+=n
    if full:
        return math.sqrt(total)/D, g, witness
    return g

def many(z):
    d,m=distances(z)
    start,end=np.triu_indices(200)
    raw=np.zeros((201,201))
    F=np.zeros((201,201))
    for j in range(0,len(start),1400):
        a=start[j:j+1400]
        b=end[j:j+1400]+1
        t=np.arange(200)[None,:]
        u=np.where((t>=a[:,None])&(t<b[:,None]),d[None,:],0.)
        v,strengths,_=block(u,axis=1)
        raw[a,b]=(strengths*u).sum(axis=1)
        F[a,b]=v*v
    best=[0.]
    ls=[()]
    for j in range(1,201):
        v=best+F[:j,j]
        i=int(np.argmax(v))
        best.append(v[i])
        ls.append(ls[i]+(j-i,))
    return ls[-1],math.sqrt(best[-1])/D,F,raw


import csv, json
from locations import data
def design():
    # Solve the two equations for the two local background responses.
    z=root(lambda t:single(t),np.zeros(2),method='lm',tol=1.e-13).x
    s,g,[(b,p,t)]=single(z,full=True)
    r=x-z
    a=b[:,None,None]*r/np.linalg.norm(r,axis=2)[:,:,None]
    print('one block',s, g, 'visibility',p, 'largest strength',max(b))
    l,u,F,M=many(z)
    print('any schedule',l,u)
    # Quantization here is for making suggestions. guarded_check.py
    # treats the entire resulting file as untrusted integer input.
    witness={'fit':[round(t*float(E_SCALE)) for t in z+center],
             'vectors':[[round(t*1e18) for t in h] for h in a.reshape(-1,2)],
             'raw':[[round(6*float(E_SCALE)*t) for t in M[i,i+1:]] for i in range(200)]}
    (data/'guarded_witness.json').write_text(json.dumps(witness,separators=(',',':'))+'\n',encoding='utf8')
    # Diagnostic comparison with at least one cut at the common fit.
    F[0,200]=-1
    y=[0.]
    paths=[[]]
    for j in range(1,201):
        scores=F[:j,j]+y
        i=int(np.argmax(scores))
        y.append(scores[i])
        paths.append(paths[i]+[j-i])
    print('others',paths[-1],math.sqrt(y[-1])/D,1-(math.sqrt(y[-1])/D/s)**2)
# Four supporting designs locate the minimizer of the selected partition.
def propose_planes(z,protected):
    dirs=[]
    if not protected:
        return {'fit':[round(t*float(E_SCALE)) for t in z+center], 'corners':[None]*4}
    eps=1.e-6 if protected else 1.e-10
    for k in range(2):
        for sign in (-1,1):
            at=z+eps*sign*np.eye(2)[k]
            r=x-at
            a=r/np.linalg.norm(r,axis=2)[:,:,None]
            if protected:
                _,_,[(b,_,_)]=single(at,full=True)
                a*=b[:,None,None]
            dirs.append([[round(t*1.e26) for t in h] for h in a.reshape(-1,2)])
    return {'fit':[round(t*float(E_SCALE)) for t in z+center], 'corners':dirs}

def planes():
    cut=[46,38,33,37,46]
    wfix=np.repeat(.99**np.array(cut),cut)
    def gradient(z):
        d,h=distances(z)
        y=np.repeat(np.add.reduceat(d,np.cumsum([0]+cut[:-1])),cut)
        return (wfix*wfix*y)@h
    planes=[]
    for protected,fn in enumerate((gradient, lambda t:single(t))):
        z=root(fn,[0.,0.],method='lm',tol=1.e-13).x
        planes.append(propose_planes(z,protected))
    (data/'localization.json').write_text(json.dumps(planes,separators=(',',':'))+'\n',encoding='utf8')

if __name__=='__main__':
    design()
    planes()


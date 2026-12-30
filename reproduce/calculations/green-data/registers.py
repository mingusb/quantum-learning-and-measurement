"""Compare the variable-memory bound against direct circuits, and check placement."""
import csv, itertools, json, math
import numpy as np
from scipy.linalg import expm
from locations import data
from figures import Plot, ink, sea, slate, clay, lilac, light, grey

# Reuse the complex trial family and whitening calculation of the fixed-size tests.
def orthogonalize(x):
    return np.linalg.qr(x)[0]


def make_model(rng, r, m):
    """Generate a complex qutrit sensor with a private qutrit ancilla."""
    def gaussian(shape):
        return rng.standard_normal(shape) + 1j * rng.standard_normal(shape)

    def generator():
        x = gaussian((3, 3))
        return (x + x.conj().T) / 2

    u = orthogonalize(gaussian((3, 3)))
    frame = orthogonalize(gaussian((9, r + 2)))
    psi, w = frame[:, 0], frame[:, 1:]

    def tangent(h):
        return 1j * np.kron(h, np.eye(3)) @ psi

    def last_response(h):
        return (w[:, -1].conj() @ tangent(h)).real

    # Remove the real response of one estimator direction. It still
    # contributes to the covariance. There are two nuisance directions.
    h0 = max((generator() for _ in range(8)), key=lambda h: abs(last_response(h)))
    generators = np.stack([h - h0 * last_response(h) / last_response(h0)
                           for h in (generator() for _ in range(r + 2))])
    e = np.column_stack([tangent(h) for h in generators])
    s = orthogonalize(rng.normal(size=(r + 3, r + 1))) * rng.uniform(.5, 2, size=r + 1)
    v = s @ s.T
    g = 2 * m * s @ (w.conj().T @ e).real
    assert np.linalg.matrix_rank(v, tol=1e-10) == r + 1
    assert np.linalg.matrix_rank(g, tol=1e-10) == r
    nuisance = np.linalg.svd(g)[2][r:].T
    horizontal = e - np.outer(psi, psi.conj() @ e)
    assert np.linalg.svd(horizontal @ nuisance, compute_uv=False)[-1] > 1e-8

    def device(theta):
        h = np.einsum("a,aij->ij", theta, generators)
        return np.kron(expm(1j * h) @ u, np.eye(3))

    return device, frame, e, s, v, g, nuisance


def compress(v, g, z, r):
    """Whiten on the support of v and keep only the r target directions."""
    lam, a = np.linalg.eigh(v)
    keep = lam > 1e-10
    a, lam = a[:, keep], lam[keep]
    root = (a * np.sqrt(lam)) @ a.T
    inverse = (a * (lam ** -.5)) @ a.T
    o = np.linalg.svd(inverse @ g, full_matrices=False)[0][:, :r]
    rot, b = o.T @ inverse, root @ o
    w = z @ rot.T
    assert np.allclose(w.conj().T @ w, np.eye(r), atol=2e-12, rtol=0)
    assert np.allclose(b @ rot @ g, g, atol=2e-11, rtol=0)
    assert np.linalg.eigvalsh(v - b @ b.T)[0] > -2e-12
    return w, b, rot @ g


def cosine(k):
    d = k + 1
    a = np.cos(np.pi * (np.arange(d)[:, None] + .5) * np.arange(d)[None, :] / d)
    a *= np.sqrt(2 / d)
    a[:, 0] = 1 / np.sqrt(d)
    return a



def pool(y,k):
    """Compute both the retained spectrum and the inclusion probabilities."""
    x=np.zeros_like(y)
    incl=np.zeros_like(y)
    if not k:return x,incl
    for i in range(k):
        level=y[i:].sum()/(k-i)
        if y[i] <= level+2e-13:
            x[i:k]=level
            incl[i:]=y[i:]/level
            break
        x[i]=y[i]
        incl[i]=1
    else:
        raise AssertionError('empty tail')
    assert abs(x.sum()-y.sum())<2e-9 and abs(incl.sum()-k)<2e-12
    return x,incl

def spectrum(r,caps):
    x=np.zeros(r)
    F=0.
    for k in (*caps,0):
        y=(np.sqrt(x)+1)**2
        F+=y.sum()-x.sum()
        x,pi=pool(y,k)
        if k:
            for j in range(k):
                assert abs(x[j:].sum()-min((k-j)*y[l:].sum()/(k-l) for l in range(j+1)))<2e-10*F
    return F

def choose(pi,k):
    """A uniform fractional offset samples fixed-size sets with the prescribed marginals."""
    c=np.cumsum(pi)
    c[-1]=k
    endpoints=np.unique(np.clip(np.round(np.r_[0,1,np.mod(c,1)],13),0,1))
    got=np.zeros(len(pi))
    pairs=[]
    for l,h in zip(endpoints[:-1],endpoints[1:]):
        if h-l<1e-12:continue
        sites=np.searchsorted(c,(l+h)/2+np.arange(k),side='right')
        assert len(np.unique(sites))==k
        got[sites]+=h-l
        pairs.append((h-l,sites))
    assert np.max(np.abs(pi-got))<1e-11
    return pairs

def plan(r,segment):
    """Specify all Kraus coefficients in a segment, without looking at the sensor."""
    x=np.zeros(r)
    out=[]
    for k in segment:
        y=(np.sqrt(x)+1)**2
        x,pi=pool(y,k)
        steps=choose(pi,k)
        complete=np.zeros(r+1)
        rules=[]
        for p,I in steps:
            pos=np.r_[0,I+1]
            scale=np.sqrt(p/np.r_[1.,pi[I]])
            complete[pos]+=scale**2
            rules.append((I,pos,scale))
        assert np.max(np.abs(complete-1))<1e-10
        out.append(rules)
    return out,np.sqrt(x)+1

def simulate(A,frame,steps,last):
    """All calculations use actual amplitudes, including nonzero angles and failed projections."""
    r=len(last)
    probs=0.
    mean=np.zeros(r)
    cov=np.zeros((r,r))
    M=cosine(r)
    compress=frame.conj().T@A@frame
    reject=A@frame-frame@compress
    branches=[]
    for roll in range(r):
        v=np.zeros(r+1,dtype=complex)
        v[0]=r**(-.5)
        branches.append((np.roll(np.arange(r),roll),v))
    for rules in [*steps,None]:
        later=[]
        for order,v in branches:
            z=compress@v
            fail=reject@v
            probs+=np.vdot(fail,fail).real
            if rules is None:
                w=np.abs(M@z)**2
                R=np.zeros((r+1,r))
                R[:,order]=M[:,1:][:,order]*last[None,:]/M[:,0:1]
                probs+=w.sum()
                mean+=w@R
                cov+=R.T@(w[:,None]*R)
            else:
                for I,pos,s in rules:
                    inds=np.r_[0,1+order[I]]
                    child=np.zeros_like(z)
                    child[inds]=s*z[inds]
                    seq=np.r_[order[I],np.delete(order,I)]
                    later.append((seq,child))
        branches=later
    return probs,mean,cov-np.outer(mean,mean)

def parts(caps):
    seg=[]
    for k in (*caps,0):
        if k:seg.append(k)
        else:
            yield tuple(seg)
            seg=[]

def verify_circuits():
    rng=np.random.default_rng(33795001)
    cases=0
    errors={'total_mass':0.,'covariance':0.,'scaled_derivative':0.,'nominal_mean':0.,
            'nuisance_response':0.}
    def check(k,A):
        errors[k]=max(errors[k],float(np.max(np.abs(A))))
    for r in [1,2,3,4]:
        profiles=[(),(0,),(r,),tuple(range(1,r+1)),tuple(range(r,0,-1)),
                  (1,r,0,r,1),(r,0,0,1,0,r),(1,1,r,r),(r,r,r,r)]
        if r>=2:profiles += [(1,2),(2,1),(1,2,1,2),(2,1,2,1),(r-1,r,1,r-1)]
        for caps in sorted(set(profiles)):
            m=len(caps)+1
            for model in range(2):
                device,original,e,s,v,g,nu=make_model(rng,r,m)
                w,B,D=compress(v,g,original[:,1:]@s.T,r)
                f=np.column_stack((original[:,0],w))
                cost=spectrum(r,caps)
                plans=[plan(r,gap) for gap in parts(caps)]
                zero=np.zeros(r+2)
                u=device(zero)
                def measure(t):
                    A=device(t)@u.conj().T
                    mu=np.zeros(r);C=np.zeros((r,r))
                    for steps,last in plans:
                        p,mean,cov=simulate(A,f,steps,last)
                        check('total_mass',p-1)
                        mu+=mean
                        C+=cov
                    return mu,C
                mu,C=measure(zero)
                check('nominal_mean',mu)
                check('covariance',C-np.eye(r)*cost/r)
                dt=1e-5/m
                jac=np.column_stack([(measure(a*dt)[0]-measure(-a*dt)[0])/(2*dt)
                                     for a in np.eye(r+2)])
                ghat=r*m/cost*B@jac
                check('scaled_derivative',ghat-g)
                check('nuisance_response',ghat@nu)
                cases+=1
    assert max(errors.values())<2e-7
    return {'circuits':cases,'largest_errors':errors}

def placement(r,k,cuts):
    alpha=math.sqrt(k/r)
    u=0.
    last=0
    for j,c in enumerate((*cuts,0),1):
        if not c:
            a=j-last
            u=math.sqrt(u*u+2*alpha*a*u+a*a)
            last=j
    return (u/(len(cuts)+1))**2

def verify_spectra():
    n=0
    for r in range(1,7):
        for m in range(1,6):
            best={}
            for ks in itertools.product(range(r+1),repeat=m-1):
                F=spectrum(r,ks)
                P=sum(math.sqrt(k) for k in ks)
                assert F<= (P+math.sqrt(m*r-sum(ks)))**2+1e-8
                if list(ks)==sorted(ks,reverse=True):
                    assert F+1e-8>=(P+math.sqrt(r))**2+(m-1)*r-sum(ks)
                    a=r
                    for k in ks:a=a+r+2*math.sqrt(k*a)
                    assert abs(a-F)<1e-8
                if len(set(ks)-{r})==1:
                    s=set(ks)-{r}
                    k=s.pop()
                    p=placement(r,k,[z==r for z in ks])
                    assert abs(p*r*m*m-F)<1e-8
                    count=ks.count(r)
                    assert p<=placement(r,k,[1]*count+[0]*(m-1-count))+1e-9
                n+=1
    return n
def figure():
    r,k=16,1
    z=[]
    with (data/'placements.csv').open('w',encoding='utf8',newline='') as h:
        w=csv.writer(h);w.writerow(['full_register_pattern','precision_fraction'])
        for big in itertools.combinations(range(16),8):
            cuts=tuple(int(j in big) for j in range(16))
            value=placement(r,k,cuts)
            w.writerow([''.join(map(str,cuts)),format(value,'.15g')])
            z.append(value)
    best=placement(r,k,[1]*8+[0]*8)
    assert max(z)<=best+1e-12
    fig=Plot('placement.pdf',460,191,'The timing of the larger register')
    fig.label(0,178,'a',11,sea,bold=True)
    fig.label(16,178,'All placements at 17 calls',10,ink,bold=True)
    fig.label(234,178,'b',11,sea,bold=True)
    fig.label(250,178,'Three placement rules',10,ink,bold=True)
    a,b=32,215
    y0,y1=36,159
    x=lambda w:a+(w-.22)/.24*(b-a)
    y=lambda h:y0+h/3000*(y1-y0)
    for p in [0,1000,2000,3000]:
        fig.label(a-4,y(p)-2.6,f'{p:,}',7.6,slate,'right')
        fig.line(a,y(p),b,y(p),light,.5)
    for d in [.24,.29,.34,.39,.44]:
        fig.label(x(d),y0-12,f'{100*d:.0f}%',7.6,slate,'mid')
    hist,edges=np.histogram(z,bins=np.linspace(.22,.46,27))
    for count,i,j in zip(hist,edges,edges[1:]):
        if count:fig.box(x(i)+.55,y0,x(j)-x(i)-1.1,max(.6,y(count)-y0),sea)
    mid=float(np.median(z))
    fig.line(x(mid),y0,x(mid),y1,'#FFFFFF',1.6)
    fig.line(x(mid),y0,x(mid),y1,ink,.85,(2,2))
    fig.line(x(best),y0,x(best),y(1040),clay,1,(3,2))
    fig.label(x(.323),y(2320),'Median 28.2%',8,ink,bold=True)
    fig.line(x(.321),y(2370),x(mid)+1,y(2370),ink,.75)
    fig.label(x(.45),y(1170),'Best 44.7%',8,clay,'right',True)
    fig.label((a+b)/2,8,'Precision retained',8.4,ink,'mid')
    a,b=261,448
    x=lambda n:a+np.log2(n)/10*(b-a)
    y=lambda h:y0+h/.7*(y1-y0)
    for p in (0,.2,.4,.6):
        fig.label(a-4,y(p)-2.6,f'{p*100:.0f}%',7.6,slate,'right')
        fig.line(a,y(p),b,y(p),light,.5)
    u=np.unique(np.rint(2**np.linspace(0,10,401))).astype(int)
    lines=[[placement(r,k,pattern) for pattern in ([1]*n+[0]*n,[0]*n+[1]*n,[1,0]*n)] for n in u]
    for i,color,dash in [(1,lilac,(5,2)),(2,clay,(2,2)),(0,sea,())]:
        fig.stroke([(x(n),y(row[i])) for n,row in zip(u,lines)],color,1.7,dash)
        pos=next(row[i] for n,row in zip(u,lines) if n==8)
        fig.dot(x(8),y(pos),color,2.25)
    for n in [1,4,16,64,256,1024]:
        fig.label(x(n),y0-12,2*n+1,7.6,slate,'mid')
    fig.label((a+b)/2,8,'Calls',8.4,ink,'mid')
    fig.label(x(42),y(.458),'Large first',8.1,sea,bold=True)
    fig.label(x(43),y(.233),'Large last',8.1,lilac,bold=True)
    fig.label(x(3.1),y(.073),'Alternating',8.1,clay,bold=True)
    fig.end()
    return {'cuts':16,'larger':8,'placements':len(z),'minimum':min(z),'median':mid,'maximum':best}

if __name__=='__main__':
    result=verify_circuits()
    print(result)
    result['schedule_enumerations']=verify_spectra()
    result['all_placements']=figure()
    (data/'registers.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(result['schedule_enumerations'],result['all_placements'])


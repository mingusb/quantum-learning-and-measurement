"""Direct qubit construction, stress tests, table and vector plot for the phase example."""
import math, json, csv
import numpy as np
from locations import data
from figures import Plot, ink, sea, slate, clay, lilac, light, grey

def designs(n,q):
    v=np.sqrt(1-q)
    u=np.minimum(q,1/n)
    nominal=np.exp((n/2)*np.log1p(-u))
    ordinary=np.exp((n/2)*np.log1p(-q))
    strength=v*np.sqrt(u/((1-u)*q))
    info=n**2*(v*v/q)*u*np.exp((n-1)*np.log1p(-u))
    upper=n**2*v**2/(1+(n-1)*q)
    return np.stack(np.broadcast_arrays(n,strength,ordinary,nominal,n**2*ordinary**2,info,upper),axis=-1)

def check_unitary(n,q):
    """Compute the control by applying the original Schur channel to a cross term."""
    v=np.sqrt(1-q)
    u=min(q,1/n)
    b=np.sqrt((1-q)*u/((1-u)*q)) if u<q else 1.
    # Columns correspond to the two controls (0 then 1).
    x,y=np.sqrt(np.array([[1+b,1-b],[1-b,1+b]])/2).T
    gates=np.array([[1,1],[v+1j*np.sqrt(q),v-1j*np.sqrt(q)]])
    source=y[:,None]*gates
    target=x[:,None]*gates*np.array([np.sqrt(1-u)+1j*np.sqrt(u),np.sqrt(1-u)-1j*np.sqrt(u)])
    U,_,Vh=np.linalg.svd(target@source.conj().T)
    T=U@Vh
    residual=np.linalg.norm(T@source-target)
    Z=np.outer(y,x)
    a=np.trace(T@(Z*np.array([[1,v],[v,1]])))
    da=np.trace(T@(Z*np.array([[0,-1j*v],[1j*v,0]])))
    # The imaginary quadrature is a single binary experiment.
    info=np.imag(n*(a**(n-1))*da)**2/(1-np.imag(a**n)**2)
    ideal=designs(float(n),q)[5]
    return float(residual),float(abs(info/ideal-1))

def schedule(rng,n,size):
    """Admissible disk chords and explicit single-use constraint, with independent encodings."""
    q=rng.uniform(.015,.985,size=(size,1))
    v=np.sqrt(1-q)
    # Random pure preparations and Haar 2x2 decoding unitaries in each slot.
    def normal(shape):return rng.normal(size=shape)+1j*rng.normal(size=shape)
    def pure():
        a=normal((size,n,2))
        return a/np.linalg.norm(a,axis=-1,keepdims=True)
    a,b=pure(),pure()
    c,d=np.moveaxis(pure(),-1,0)
    T=np.array([[c,-d.conj()],[d,c.conj()]]).transpose(2,3,0,1)
    t=T*b[:,:,None,:]*a.conj()[:,:,:,None]
    z=t[:,:,0,0]+t[:,:,1,1]+v*(t[:,:,0,1]+t[:,:,1,0])
    dz=1j*v*(t[:,:,0,1]-t[:,:,1,0])
    has=np.ones((size,),dtype=complex)
    der=np.zeros_like(has)
    for i in range(n):
        has,der=has*z[:,i],der*z[:,i]+has*dz[:,i]
    got=abs(der)**2+np.real(has.conj()*der)**2/(1-abs(has)**2)
    ideal=designs(n,q[:,0])[:,5]
    assert np.all(got>=0) and np.all(got<=ideal*(1+2e-12))
    return len(got)

def resets():
    checks=0
    for q in sorted(set([1/d for d in (2,3,5,17,75,128)]+list(np.linspace(.005,.99,53)))):
        n=np.arange(1,513,dtype=float)
        r=designs(n,q)
        ip=r[:,5]/n
        caps=np.arange(1,513)
        k=np.minimum(caps,math.floor(1/q))
        assert np.max(np.abs(np.maximum.accumulate(ip)-ip[k-1]))<2e-11
        assert np.all(r[:,4]<=r[:,5]+1e-10)
        assert np.all(r[:,5]<=r[:,6]*(1+2e-13))
        assert np.min(r[:,5]/r[:,6])>1/math.e
        checks+=len(caps)
    return checks

def plot():
    q=1/64
    n=np.unique(np.rint(2**np.linspace(0,12,801))).astype(int)
    ref=designs(n,q)
    with (data/'visibility.csv').open('w',encoding='utf-8',newline='') as handle:
        writer=csv.writer(handle)
        writer.writerow(['calls','population_difference','basis_contrast','optimized_contrast','basis_information','optimized_information','joint_upper'])
        for row in ref:writer.writerow([int(row[0])]+[format(v,'.15g') for v in row[1:]])
    fig=Plot('visibility.pdf',460,187,'When to change the phase encoding')
    for panel,head,ticks,top,offset in [
        (0,'Information per call',[0,16,32,48,64],64,0),
        (1,'Contrast at readout',[0,.25,.50,.75,1],1,235)]:
        x0,x1=offset+25,offset+213
        y0,y1=33,156
        X=lambda x:x0+np.log2(x)*(x1-x0)/12
        Y=lambda y:y0+y*(y1-y0)/top
        fig.label(offset+1,174,'a' if panel==0 else 'b',11,sea,bold=True)
        fig.label(offset+17,174,head,10,ink,bold=True)
        for k in ticks:
            fig.line(x0,Y(k),x1,Y(k),light,.5)
            fig.label(x0-5,Y(k)-2.6,f'{k:g}',7.8,slate,'right')
        for k in [1,4,16,64,256,1024,4096]:
            fig.label(X(k),y0-13,k,7.6,slate,'mid')
        fig.label((x0+x1)/2,4,'Calls before readout',8.4,ink,'mid')
        fig.line(X(64),y0,X(64),y1,slate,.65,(2,3))
        def draw(col,style,width,curve):
            fig.stroke(zip(map(X,n),map(Y,curve)),col,width,style)
        if panel==0:
            draw(lilac,(4,3),1.4,ref[:,6]/n)
            draw(clay,(),1.65,ref[:,4]/n)
            draw(sea,(),1.95,ref[:,5]/n)
            fig.label(X(84),Y(59),'Joint bound',8.2,lilac)
            fig.label(X(128),Y(27),'Optimized',8.2,sea,bold=True)
            fig.label(X(320),Y(5),'Basis',8.2,clay)
        else:
            draw(clay,(),1.65,ref[:,2])
            draw(sea,(),1.95,ref[:,3])
            fig.label(X(108),Y(.66),'Optimized',8.2,sea,bold=True)
            fig.label(X(281),Y(.17),'Basis',8.2,clay)
        fig.dot(X(64),Y(ref[np.where(n==64)[0][0],5]/64 if not panel else (1-q)**32),sea,2.45)
    fig.end()

def main():
    rng=np.random.default_rng(1374651)
    errs=[check_unitary(n,q) for q in (.0001,.001,.005,1/64,.1,.34,.5,.9,.99)
          for n in (*range(1,65),80,100,128,256,512,1024,2048,4096,10001,16384)]
    rms=np.max(errs,axis=0)
    assert rms[0]<1e-11 and rms[1]<1e-9
    checks={'direct_constructions':len(errs),
            'largest_unitary_residual':float(rms[0]),
            'largest_relative_information_error':float(rms[1]),
            'random_schedules':sum(schedule(rng,n,192) for n in range(1,33)),
            'depth_checks':resets()}
    (data/'phase.json').write_text(json.dumps(checks,indent=2)+'\n',encoding='utf-8')
    plot()
    print(checks)
    print(designs(np.array([64.,512.,4096.]),1/64))
if __name__=='__main__':main()


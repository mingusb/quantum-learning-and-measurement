"""Independent direct matrix reconstruction of a one-call retry measurement.
The Lean witness uses exact real and complex arithmetic.
"""
import numpy as np

def gram(x):
    return x.conj().T @ x

def gap(x, y):
    return float(np.max(abs(x-y)))

def reconstruct(k):
    s = np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])
    rotations = np.array([[425,-136,200],[200,425,-136],[-136,200,425]],float)/489
    gates = rotations[None,:,:]*s[:,None,:]*s[:,:,None]
    bell = np.eye(3).ravel()/np.sqrt(3)
    exchange = np.eye(9).reshape(3,3,9).transpose(1,0,2).reshape(9,9)
    pulse = 2*np.outer(bell,bell)-exchange
    calls = [np.kron(gate,np.eye(3)) for gate in gates]
    P = np.stack([v@pulse@v@bell for v in calls],axis=1)
    vals, basis = np.linalg.eigh(gram(P))
    F = P@basis@np.diag(vals**(-.5))@basis.T
    Y = np.stack([v.T@F[:,i] for i,v in enumerate(calls)],axis=1)
    R = ((k-1)*np.eye(4)+np.ones((4,4)))/np.sqrt(k*k+3)
    x, y, w = (gram(q)[0,1] for q in [P,Y,R])
    t = (x-w)/(y-w)
    L = np.linalg.solve(gram(P), P.T)
    K, T, H = np.sqrt(1-t)*R@L, np.sqrt(t)*Y@L, np.eye(9)-P@L
    checks = {
        'gate': max(gap(gram(v),np.eye(9)) for v in calls),
        'pulse':gap(gram(pulse),np.eye(9)),
        'readout':gap(gram(F),np.eye(4)),
        'split':gap(gram(P),(1-t)*gram(R)+t*gram(Y)),
        'complete':gap(gram(K)+gram(T)+gram(H),np.eye(9)),
        'guess':gap(K@P,np.sqrt(1-t)*R),
        'retry':gap(T@P,np.sqrt(t)*Y),
        'outside':gap(H@P,np.zeros_like(P)),
        'third':max(gap(F.T@v@T@P[:,i],np.sqrt(t)*np.eye(4)[:,i]) for i,v in enumerate(calls)),
    }
    assert 0<t<1 and max(checks.values()) < 1.e-13
    err = (1-t)*3/(k*k+3)
    eps = 5e-6
    return dict(k=k, x=float(x), y=float(y), w=float(w), retry=float(t),
                err=float(err), worst_retry=float(t+2*eps),
                worst_error=float(err+(2+t)*eps), max_residual=max(checks.values()))

if __name__=="__main__":
    for k in [183,185,186,216,240,242]:
        print(reconstruct(k))

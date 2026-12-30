"""Rational three-call comparison. No SDP solver and no floating-point decisions."""
import itertools, json
import sympy as s
from locations import data

Q = s.Rational
N = 8
v = Q(3,4)
X = s.Matrix([[1,v],[v,1]])
flip, Z = s.Matrix([[0,1],[1,0]]), s.diag(1,-1)
tensor = s.kronecker_product
R = tensor(X,X,X)
A = [tensor(*[flip if i == j else Z for j in range(3)]) for i in range(3)]
H = s.diag(*[x.bit_count() for x in range(N)])
D = H*R - R*H
Rinv = R.inv()
half = Q(1,2)

def total(a,b,t,kind):
    c = (half-a-b)/2
    return s.diag(a,b,c,c,c,c,b,a) + t*(A[0]+A[1]+(A[2] if kind=='joint' else s.zeros(N)))

def witness(F):
    """Solve the real symmetric Sylvester equation, retaining exact fractions."""
    P = R*F
    hs = [(i,j) for i in range(N) for j in range(i,N)]
    B = s.zeros(len(hs))
    rhs = (D*P.T-P*D)/2
    for w,(i,j) in enumerate(hs):
        E = s.zeros(N)
        E[i,j] = E[j,i] = 1
        T = P*E+E*P.T
        for k,(r,c) in enumerate(hs):
            B[k,w] = T[r,c]
    x = B.inv(method='DM')*s.Matrix([rhs[i,j] for i,j in hs])
    S = s.zeros(N)
    for k,(i,j) in enumerate(hs):
        S[i,j] = S[j,i] = x[k]
    L = D/2+S
    assert L-L.T==D and F*L*Rinv+(F*L*Rinv).T==s.zeros(N)
    return L

def compute(kind,a,b,t,lo,up):
    a,t,lo,up = map(Q,(a,t,lo,up))
    b = Q(b) if b else (half-a)/3
    F = total(a,b,t,kind)
    assert F==F.T and F.trace()==1 and all(F[:k,:k].det()>0 for k in range(1,N+1))
    # Normalization on the span of arbitrary, independently chosen phase channels.
    for idx in itertools.product(range(3),repeat=3):
        M=tensor(*[[s.eye(2),flip,s.Matrix([[0,-1],[1,0]])][i] for i in idx])
        assert (F*M).trace()==int(sum(idx)==0)
    L = witness(F)
    G = 4*L*Rinv*L.T
    lower = (F*G).trace()
    assert lo<lower<up
    p = G[0,0]+G[7,7]
    r = G[1,1]+G[6,6]
    w = sum(G[i,i] for i in range(2,6))/2
    t2 = ((A[0]+A[1])*G).trace()
    t3 = ((A[0]+A[1]+A[2])*G).trace()
    z = (r+2*w)/3
    if kind=='parallel':
        assert max(p,z) < 2*up
    elif kind=='fixed':
        x,y,h = 2*up-p,2*up-r,2*up-w
        assert min(x,y,h)>0
        rest = t2**2/(16*h)-x-y
        assert rest<0 or rest**2<4*x*y
    elif kind=='joint':
        d = abs(t3)/6
        e = z-p+2*d
        assert e>0 and z/2+d*d/(2*e)<up
    else:
        raise ValueError(kind)
    return {'a':str(a),'b':str(b),'t':str(t),
            'J_at_total':str(lower), 'interval':[str(lo),str(up)],
            'coefficients':list(map(str,(p,r,w,t2,t3))),
            'L':[[str(L[i,j]) for j in range(N)] for i in range(N)]}

if __name__=='__main__':
    steps=[('parallel','.299068',None,'0','2.113401','2.113403'),
           ('fixed','.36126','.03652','-.02911','2.177865','2.177869'),
           ('joint','.36465',None,'-.020781','2.187460','2.187462')]
    out={}
    for record in steps:
        r=compute(*record)
        out[record[0]]=r
        print(record[0],record[-2],'< J <',record[-1])
    (data/'order.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')


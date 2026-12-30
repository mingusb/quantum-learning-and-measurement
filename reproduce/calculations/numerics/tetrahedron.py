"""An integer certificate for two queries and four qutrit gates.

All input-output indices are interleaved, with each input first. The
construction uses ordinary, unnormalized Choi vectors. No SDP solver,
random seed, floating-point arithmetic or network access is needed.
Run python tetrahedron.py for the exact checks.
"""
from itertools import product
from fractions import Fraction as F


D=range(3)
BASE=((425,-136,200),(200,425,-136),(-136,200,425))
SIGNS=((1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1))
A=(
 (4,3,12,-2,-2,0),
 (3,14,7,0,12,7),
 (12,7,14,3,0,7),
 (-2,0,3,4,-2,12),
 (-2,12,0,-2,4,3),
 (0,7,7,12,3,14))
B=(
 (30,14,15,-12,5,-19,-7),
 (14,24,15,10,10,-29,10),
 (15,15,34,-9,9,-22,14),
 (-12,10,-9,16,2,5,3),
 (5,10,9,2,17,-15,2),
 (-19,-29,-22,5,-15,36,-13),
 (-7,10,14,3,2,-13,17))
V=233655257641
R=118727919959
Z=272342305400832
triples=list(product(D,repeat=3))
rows=list(product(D,repeat=4))

def build():
    a=[5,7,11,15,19,21]
    b=[0,4,8,10,12,20,24]
    mat={}
    def fill(indices,block,t):
        args=[tuple((a+t)%3 for a in triples[i]) for i in indices]
        for i,x in enumerate(args):
            for j,y in enumerate(args):
                assert (x,y) not in mat
                mat[x,y]=block[i][j]
    fill(a,A,0)
    for t in D:fill(b,B,t)
    return [[mat.get((x,y),0) for y in triples] for x in triples]

N=build()
def triple(x):
    return 9*x[0]+3*x[1]+x[2]
def trans(x):
    return x[2:]+x[:2]
def lift(x,y):
    return N[triple(x)][triple(y)]*(x[3]==y[3])
def coef(x,y):
    return 3*(lift(x,y)+lift(trans(x),trans(y)))+(x==y)
H=[[coef(x,y) for y in rows] for x in rows]
W=[[V*h+R*(i==j) for j,h in enumerate(row)] for i,row in enumerate(H)]
gates=[[[s[i]*s[j]*BASE[i][j] for j in D] for i in D] for s in SIGNS]
kets=[[U[b][a]*U[d][c] for a,b,c,d in rows] for U in gates]

def pivots(A):
    """Leading principal minors by fraction-free symmetric elimination."""
    a=[list(row) for row in A]
    z=1
    for i in range(len(a)):
        p=a[i][i]
        assert p>0
        yield p
        for j in range(i+1,len(a)):
            for k in range(i+1,len(a)):
                v=p*a[j][k]-a[j][i]*a[i][k]
                assert v%z==0
                a[j][k]=v//z
        z=p

def verify():
    for i,j in product(D,repeat=2):
        for U in gates:
            assert sum(U[a][i]*U[a][j] for a in D)==489**2*(i==j)
        assert sum(U[i][j] for U in gates)==4*425*(i==j)
    # Contract the second output with an identity and sum the second input.
    # The contraction on the first channel then also uses trace preservation.
    for i,j in product(range(9),repeat=2):
        assert sum(N[3*i+x][3*j+x] for x in D)==64*(i==j)
    assert Z==V*(6*3*64+9)+9*R
    assert all(row==list(col) for row,col in zip(H,zip(*H)))
    pt=list(pivots(H))
    assert len(pt)==81 and V>0 and R>0
    gram=[[sum(row[j]*s[i]*t[j] for i,row in enumerate(W) for j in range(81))
           for t in kets] for s in kets]
    assert gram==[[Z*489**4*(i==j) for j in range(4)] for i in range(4)]
    # The optimal sequential circuit. Work before the factor 1/sqrt(3) from the Bell pair.
    a=F(425,489)
    b=2*a*a-1
    c2=(1-b*b)/3
    assert b>F(1,2) and 3*c2==4*a*a*(1-a*a)
    dt=lambda i,j: int(i==j)
    cent=[[[F(U[i][j],489)-a*dt(i,j) for j in D] for i in D] for U in gates]
    for g,h in product(range(4),repeat=2):
        assert sum(cent[g][i][j]*cent[h][i][j] for i,j in product(D,repeat=2))==(4*dt(g,h)-1)*(1-a*a)
        # Squared coefficient of V for the frame and exact amplitudes
        # after multiplication by c, with c^2 replaced by its rational value.
        assert F(1,4)+(4*dt(g,h)-1)*a*a*(1-a*a)/(3*c2)==dt(g,h)
        assert 2*a*a*(4*dt(g,h)-1)*(1-a*a)/3==(4*dt(g,h)-1)*c2/2
    indices=list(product(D,repeat=2))
    def step(p,q):
        i,j=p
        k,l=q
        return F(2,3)*dt(i,j)*dt(k,l)-dt((j,i),(k,l))
    assert all(sum(step(x,p)*step(x,q) for x in indices)==dt(p,q)
               for p,q in product(indices,repeat=2))
    for g,U in enumerate(gates):
        for i,j in indices:
            amplitude=sum(F(U[i][k]*U[l][m],489**2)*step((k,j),(l,m))
                          for k in D for l,m in indices)
            assert amplitude==b*dt(i,j)+2*a*cent[g][i][j]
    lo,hi=F(496367873,10**9),F(496367874,10**9)
    assert 0<lo and lo**2<c2<hi**2 and hi<b
    e=F(15494,10**8)
    assert e<1-(b+3*hi)**2/4<1-(b+3*lo)**2/4<F(15496,10**8)
    return dict(positive_minors=len(pt),normalization=Z,gram_diagonal=gram[0][0],
                gram_off_diagonal=0,sequential_norm_lower=str(b),
                sequential_error_greater_than=str(e),joint_success=1)
if __name__=='__main__':
    print(verify())


"""Exact finite stopping policies and checks independent of the asymptotic analysis."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import cos, sin, sqrt, pi
from random import Random
from locations import data
import json

def hull_rule(width, later):
    """Exact value and duration law for a Bellman node with rational inputs.

    width is the nondecreasing list of cumulative generator widths at the
    permitted stopping positions. later gives optimal continuation values.
    All probabilities and optimality certificates use fractions.
    """
    assert len(width)==len(later)>0
    a=list(map(F,width))
    b=list(map(F,later))
    assert a==sorted(a) and a[0]>=0
    winners={}
    for j,x in enumerate(a):
        if x not in winners or b[winners[x]]<b[j]:
            winners[x]=j
    z=winners.pop(0,None)
    def slope(i,j):
        return (b[i]-b[j])/(a[j]-a[i])
    hull=[]
    for j in winners.values():
        while len(hull)>1 and slope(hull[-2],hull[-1])>=slope(hull[-1],j):
            hull.pop()
        hull.append(j)
    q=[F(0)]*len(a)
    if not hull:
        q[z]=F(1)
        return b[z],q
    mark=len(hull)-1
    H=F(0)
    while True:
        j=hull[mark]
        first=a[j]/(1-H)
        if mark==0:break
        i=hull[mark-1]
        s=slope(i,j)
        if s<=first:break
        H+=(a[j]-a[i])/s
        assert H<1
        mark-=1
    value=b[j]+first*a[j]
    if z is not None and b[z]>=value:
        q[z]=F(1)
        return b[z],q

    # The exact, square-root-valued tails are rational as well.
    next_root=F(1)
    for i,k in zip(hull[mark:],hull[mark+1:]):
        new_root=first/slope(i,k)
        q[i]=next_root**2-new_root**2
        next_root=new_root
    q[hull[-1]]=next_root**2
    assert min(q)>=0 and sum(q)==1

    # Independently certify the optimizer by the full Bellman gradient.
    # Equal cumulative widths that tie after the last positive mass cost 0.
    S=F(0)
    reciprocal=F(0)
    tail=F(1)
    old=F(0)
    grad=[]
    for x,y,p in zip(a,b,q):
        if x>old:
            root=sqrt_fraction(tail)
            assert root>0
            S+=(x-old)*root
            reciprocal+=(x-old)/root
        grad.append(reciprocal)
        old=x
        tail-=p
    assert value==S*S+sum(p*y for p,y in zip(q,b))
    assert S==first
    assert all(S*t+y<=value and (p==0 or S*t+y==value)
               for p,t,y in zip(q,grad,b))
    return value,q

def sqrt_fraction(x):
    from math import isqrt
    f=F(isqrt(x.numerator),isqrt(x.denominator))
    assert f*f==x
    return f

@lru_cache(maxsize=None)
def inventory(d):
    if not d:return F(0),()
    lengths=sorted(set(d))
    later=[]
    for k in lengths:
        r=list(d)
        r.remove(k)
        later.append(inventory(tuple(r))[0])
    x,q=hull_rule(lengths,later)
    return x,tuple(zip(lengths,q))

def cap_table(L,M):
    vals=[F(0)]
    for m in range(1,M+1):
        w=list(range(1,min(m,L)+1))
        x,p=hull_rule(w,[vals[m-i] for i in w])
        q,r=divmod(m,L)
        assert x==m*L-F(r*(L-r),q+1)
        assert sum(v for t,v in zip(w,p) if t not in (L,r))==0
        if r:
            assert p[r-1]==1-F(q,q+1)**2
        vals.append(x)
    return vals

def iso_root(fn,l,h,digits=24):
    l,h=F(l),F(h)
    assert fn(l)<0<fn(h)
    while h-l>F(1,10**digits):
        m=(l+h)/2
        if fn(m)<0:l=m
        else:h=m
    return l,h

def decision_three():
    # With t=sqrt(x), (t^2+3t+4)/(2 sqrt(t^2+2t+2))=2.
    # Both sides of the squared comparison are positive, and the polynomial
    # is strictly increasing above 1. The root is bracketed exactly.
    l,h=iso_root(lambda t:t**4+6*t**3+t**2-8*t-16,1,F(17,10))
    p=(1/h**2,1/l**2)
    # phi'(x) at the root = 2(t+1)/(t(t^2+3t+4)).
    tlo=2+2*(l+1)/(h*(h*h+3*h+4))
    thi=2+2*(h+1)/(l*(l*l+3*l+4))
    assert F(43923912936568,10**14)<p[0]<p[1]<F(43923912936569,10**14)
    assert F(230782425720407,10**14)<tlo<thi<F(230782425720408,10**14)
    assert 5<tlo**2<thi**2<F(11,2)
    return {'root':[str(l),str(h)], 'p_interval':[str(x) for x in p],
            'slope_interval':[str(tlo),str(thi)],
            'p':float(p[0]),'slope':float(tlo)}

def main():
    r=Random(511543)
    for i in range(1500):
        k=r.randint(1,11)
        h=sorted(r.randint(0,19) for _ in range(k))
        b=[F(r.randint(0,100),r.randint(1,8)) for _ in h]
        hull_rule(h,b)
    for L in range(1,13):
        cap_table(L,L*12)
    tests=0
    best=(F(1),())
    for n in range(1,7):
        for d in combinations_with_replacement(range(1,8),n):
            v,q=inventory(d)
            w=sum(x*x for x in d)
            assert (v==w) if d[0]==d[-1] else (v>w)
            counts=[sum(i>=j for i in d) for j in range(1,d[-1]+1)]
            s=sum(sqrt(k) for k in counts)
            assert float(v)<=s*s+1e-9 and float(v)>=2*s*s/3-1e-9
            if v/w>best[0]: best=(v/w,d)
            tests+=1
    assert inventory((1,2))==(F(11,2),((1,F(3,4)),(2,F(1,4))))
    result={'hull_random':1500,'cap_nodes':sum(L*12 for L in range(1,13)),
            'inventories':tests,'max_ratio_finite_grid':[float(best[0]),best[1]],
            'decision':decision_three()}
    for d in [(1,2),(1,2,4),(1,1,1,3,5),(1,2,3,4,5)]:
        v,q=inventory(d)
        result[str(d)]={'declared':sum(x*x for x in d),'stopped':str(v),
                        'first_probabilities':{str(i):str(p) for i,p in q}}
    print(result['decision']['p'],result['decision']['slope'])
    print(tests,best[1],float(best[0]))
    print(result['(1, 2, 4)'])
    (data/'stopping.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')

if __name__=='__main__':main()


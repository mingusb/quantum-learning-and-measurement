"""Check the contact calculation against the field samples, using exact integer arithmetic."""
from fractions import Fraction as Q
from pathlib import Path
import re,csv

def e_int():
    folder=Path(__file__).resolve().parent
    src=folder/'field.csv'
    if not src.exists():
        src=folder.parent/'results/field.csv'
    with src.open(encoding='utf8') as f:
        rows=list(csv.DictReader(f))
    assert len(rows)==401 and all(Q(row['t'])==250*i for i,row in enumerate(rows))
    points=[]
    for j in range(200):
        for row in rows[2*j:2*j+3]:
            pair=[(Q(row['emb_F'+k])+Q(row['moon_F'+k]))*10**70 for k in 'px']
            assert all(v.denominator==1 for v in pair)
            points.append(list(map(int,pair)))
    lean=folder/'ReceiverData.lean'
    if not lean.exists():lean=folder.parent/'proofs/ReceiverData.lean'
    if lean.exists():
        raw=lean.read_text('utf8').split('def table : List Cell := [',1)[1].split(']',1)[0]
        loaded=[[int(i) for i in re.findall(r'-?\d+',r)[:6]]
                for r in raw.splitlines() if '⟨⟨⟨' in r]
        assert len(loaded)==200
        assert all(row==sum(points[3*j:3*j+3],[]) for j,row in enumerate(loaded))
    return points
from decimal import Decimal, getcontext

def moments(e):
    g=[0,0]
    total=0
    w=[0,0]
    logs=[]
    for j in range(200):
        n=200-j
        prior=total
        for i in range(2):
            a,b,c=(e[3*j+k][i] for k in range(3))
            p=[g[i],6*a,-9*a+12*b-3*c,4*a-8*b+4*c]
            total+=sum(x*y*(n*(840//(1+k+l))-840//(2+k+l))
                       for k,x in enumerate(p) for l,y in enumerate(p))
            g[i]+=a+4*b+c
            assert sum(p)==g[i]
            w[i]+=2*n*a+4*(2*n-1)*b+(2*n-2)*c
        logs.append((j,*g,total-prior,total))
    scale=Q(500**2,10**70)
    return total,scale**2*total/(36*840),[x*scale/12 for x in w],logs

def show(q):
    return str(Decimal(q.numerator)/Decimal(q.denominator))

def orientations(w,lo,hi,diff_min,diff_max):
    """Bounds for two smooth capture laws. Determinants, moments and time use fractions.

    The contact disk is pulled back by the exact end map J. For either unit
    axis u, the first iterate Ju has a norm error at most 2e-64. The exact
    and approximate norms are below 2, hence the squared error is at most
    8e-64 in absolute value. See DustAxes, DustJacobian and DustDirectional.
    """
    eps=Q(1,10**33)
    sq_error=Q(8,10**64)
    # The component squared in the capture law is perpendicular to u.
    # d_E therefore uses ||J north||^2 and d_N uses ||J east||^2.
    for axis,sign,lb,ub in [('east',-1,-11199621066,-11199621065),
                            ('north',1,72618306450,72618306451)]:
        sq=(1+sign*w[0])**2+w[1]**2
        assert sq<2 and sq>sq_error
        a=(sq-sq_error)/hi**3-1
        b=(sq+sq_error)/lo**3-1
        lower=diff_min-eps*b/64
        upper=diff_max-eps*a/64
        assert Q(lb,10**79)<lower<upper<Q(ub,10**79)
        print(axis,'contrast variation',show(eps))
        print(axis,'capture lower',show(lower))
        print(axis,'capture upper',show(upper))
    # Separate gain bounds from DustExchange.impact_result.
    tol_min=diff_min/Q(2158927182901777654,10**53)
    tol_max=diff_max/Q(2158927182901777653,10**53)
    assert Q(14224353158,10**44)<tol_min<tol_max<Q(14224353159,10**44)
    print('uniform tolerance lower',show(tol_min))
    print('uniform tolerance upper',show(tol_max))

def main():
    getcontext().prec=100
    n,y,w,_=moments(e_int())
    print('integer energy',n)
    print('energy',show(y))
    print('first shear',*(show(x) for x in w))
    assert y>0
    error=Q(11,10**96)
    lo=1-2*y-error
    hi=1-2*y+error
    assert 0<lo<=hi<1
    diff_min=(1-hi)/(4*hi)
    diff_max=(1-lo)/(4*lo)
    assert Q(307093426926778584899695912,10**95)<diff_min<diff_max<Q(307093426926778584899695913,10**95)
    print('net lower',show(diff_min))
    print('net upper',show(diff_max))
    print('net leading',show(y/2))
    orientations(w,lo,hi,diff_min,diff_max)
    return n,y,diff_min,diff_max
if __name__=='__main__':main()


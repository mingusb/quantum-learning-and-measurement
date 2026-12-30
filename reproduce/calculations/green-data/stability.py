"""Exact bounds for a mistuned waveform and non-stationary visibility.

All arithmetic for the inequalities uses integers or rational numbers.
The calculation evaluates the same orientation filter as receiver.py.
"""
import csv, json, math
from fractions import Fraction as F
from locations import base, data
from profile_check import WT, DEN, EI, E_SCALE, e_int, verify, rootup

def measure():
    rows=json.loads((data/'profile_witness.json').read_text(encoding='utf-8'))
    five=rows['any-99-200']
    s1=rows['equal-99-200']
    dp=e_int()
    lo=F(verify(five,dp)['lo16'],EI)
    hi=F(verify(s1,dp)['hi16'],EI)
    # Change the mass attribution but keep the Moon internal term.
    with (base/'results'/'field.csv').open(encoding='utf-8') as f:
        src=list(csv.DictReader(f))
    delta=[]
    for i in range(200):
        for j in range(2*i,2*i+3):
            d=[(F(src[j]['assign_F'+c])-F(src[j]['emb_F'+c]))*10**44*E_SCALE for c in 'px']
            assert all(x.denominator==1 for x in d)
            delta.append(list(map(int,d)))
    L=sum(w*math.isqrt(x*x+y*y) for w,(x,y) in zip(WT,dp))
    mean=[sum(w*t[k] for w,t in zip(WT,delta)) for k in (0,1)]
    raw=F(DEN*max(rootup(x*x+y*y) for x,y in delta),L)
    alt=F(max(rootup((DEN*x-mean[0])**2+(DEN*y-mean[1])**2) for x,y in delta),L)
    assert raw<F(929,10**6) and alt<F(225,10**7)
    # A common scalar normalization cancels in the response ratio.
    dist=five['mix']
    g=[[sum(s['weight']*s['h'][j][k] for s in dist) for k in (0,1)] for j in range(len(dp))]
    gm=[sum(w*t[k] for w,t in zip(WT,g)) for k in (0,1)]
    g=[[DEN*x-gm[0],DEN*y-gm[1]] for x,y in g]
    assert all(sum(w*h[k] for w,h in zip(WT,g))==0 for k in (0,1))
    def dot(z):
        return sum(w*(x*p+y*q) for w,(x,y),(p,q) in zip(WT,g,z))
    response=F(dot(delta),dot(dp))
    assert F(17284,10**7)<response<F(17285,10**7)
    ell=[46,38,33,37,46]
    assert all(s['lengths']==ell for s in dist)
    v=F(99,100)
    ceiling=F(991,1000)
    radius=F(1,10**4)
    C=F(298463,10**6)
    assert sum((k*v**k)**2 for k in ell)<(200*C)**2
    # For each block, the single-readout visibility divided by the
    # block visibility is a product over all omitted panels.
    margin=lo-C*radius
    assert margin>0
    rel=(v/ceiling)**(200-min(ell))
    bound=(rel*margin/(hi+v**200*radius))**2
    assert bound>F(433,100)
    def max_error(factor):
        # optional conservative tolerance for an integer target gain
        r=F(rootup(factor*10**18),10**9)
        return (rel*lo-r*hi)/(rel*C+r*v**200)
    assert max_error(1)>F(2,1000)
    return dict(relative_max_raw_ceil=float(raw),relative_max_centered_ceil=float(alt),
        relative_change_Jacobi=float(response),max_per_panel=float(ceiling),
        normalized_pointwise_error=float(radius),guaranteed_ratio=float(bound),
        conservative_radii={str(k):float(max_error(k)) for k in (1,2,3,4)})

if __name__=='__main__':
    info=measure()
    print(info)
    (data/'stability.json').write_text(json.dumps(info,indent=2)+'\n',encoding='utf8')


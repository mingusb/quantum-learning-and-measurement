"""Integer certificate checker for the receiver's timing and background fit.

Only the Python standard library and the decimal numbers in field.csv are used.
Units for coordinates are 10^-44 s^-2. Multipliers with the prefix V are
visibility amplitudes. Rounding in this file is directed outwards.
"""
import csv,json,math
from fractions import Fraction as Q
from locations import base,data

PANELS=200
WT=(1,4,1)*PANELS
DEN=sum(WT)
CTRL=10**14
E_SCALE=10**26
EI=10**16
def ceildiv(a,b):
    return -((-a)//b)

def rootup(a):
    r=math.isqrt(a)
    return r+int(r*r<a)

def e_int():
    with (base/'results'/'field.csv').open(encoding='utf-8') as f:
        a=list(csv.DictReader(f))
    assert len(a)==401 and all(Q(r['t'])==250*i for i,r in enumerate(a))
    e=[]
    for j in range(PANELS):
        for i in (2*j,2*j+1,2*j+2):
            pair=[(Q(a[i]['emb_F'+k])+Q(a[i]['moon_F'+k]))*10**44*E_SCALE for k in 'px']
            assert all(v.denominator==1 for v in pair)
            e.append([int(v) for v in pair])
    return e

def dual_upper(e,fit,cap,discount,regular,exclude=None):
    # The supremum over all legal schedulings. Every summand is rounded up.
    ns=[a*rootup((x-fit[0])**2+(y-fit[1])**2) for (x,y),a in zip(e,WT)]
    prefix=[0]
    for j in range(PANELS):prefix.append(prefix[-1]+sum(ns[3*j:3*j+3]))
    step=[(discount**j,100**j) for j in range(cap+1)]
    def arc(i,j):
        num,den=step[j-i]
        return ceildiv((prefix[j]-prefix[i])*num,den)**2
    opt=[0]
    for j in range(1,PANELS+1):
        if regular and j%cap:
            opt.append(-1)
        elif regular:
            opt.append(opt[j-cap]+arc(j-cap,j))
        else:
            opt.append(max(opt[i]+arc(i,j) for i in range(max(0,j-cap),j)))
    assert opt[-1]>0
    if exclude is None:return rootup(opt[-1])
    # Paths avoiding exactly one complete sequence of lengths. The first
    # deviation enters state 'other', which subsequently admits every edge.
    assert not regular and sum(exclude)==PANELS
    named={0:0}
    pos=0
    expected={}
    for ell in exclude:
        expected[pos]=pos+ell
        named[pos+ell]=named[pos]+arc(pos,pos+ell)
        pos+=ell
    other=[None]
    for j in range(1,PANELS+1):
        candidates=[]
        for i in range(max(0,j-cap),j):
            if other[i] is not None:candidates.append(other[i]+arc(i,j))
            if i in named and expected[i]!=j:candidates.append(named[i]+arc(i,j))
        other.append(max(candidates,default=None))
    return rootup(other[-1])

def verify(d,e=None):
    if e is None:e=e_int()
    cap,disc,fixed=int(d['max']),int(d['v100']),bool(d['fixed'])
    assert 1<=cap<=PANELS and 1<=disc<=100 and (not fixed or PANELS%cap==0)
    assert len(d['fit'])==2 and all(type(x) is int for x in d['fit'])
    hi=dual_upper(e,d['fit'],cap,disc,fixed)
    steps=d['mix']
    total=sum(s['weight'] for s in steps)
    assert total>0 and all(type(s['weight']) is int and s['weight']>0 for s in steps)
    # Recenter the approximate attainable directions by exactly the mean over
    # the chosen random schedule, then scale them together to unit variance.
    for s in steps:
        cuts=s['lengths']
        assert sum(cuts)==PANELS and all(type(k) is int and 1<=k<=cap for k in cuts)
        assert not fixed or min(cuts)==cap
        assert len(s['h'])==len(e) and all(len(p)==2 and all(type(z) is int for z in p) for p in s['h'])
    rem=[sum(s['weight']*sum(w*h[k] for w,h in zip(WT,s['h'])) for s in steps) for k in (0,1)]
    num=var=0
    check=[0,0]
    for s in steps:
        weight=s['weight']
        XY=[(DEN*total*x-rem[0],DEN*total*y-rem[1]) for x,y in s['h']]
        for k in (0,1):
            check[k]+=weight*sum(w*h[k] for w,h in zip(WT,XY))
        num+=weight*sum(w*(e1*x+e2*y) for (x,y),w,(e1,e2) in zip(XY,WT,e))
        j=0
        for ell in s['lengths']:
            max2=max(x*x+y*y for x,y in XY[j:j+3*ell])
            var+=weight*ceildiv(max2*100**(2*ell),disc**(2*ell))
            j+=3*ell
        assert j==len(e)
    assert check==[0,0] and var>0 and num>0
    # The common scale DEN*total*CTRL cancels in the lower certificate.
    lo=num//rootup(total*var)
    assert 0<lo<=hi
    norms=[(w,x*x+y*y) for w,(x,y) in zip(WT,e)]
    normlo=sum(w*math.isqrt(n) for w,n in norms)
    normhi=sum(w*rootup(n) for w,n in norms)
    lo16=(EI*lo)//normhi
    hi16=ceildiv(EI*hi,normlo)
    return {'lo16':lo16,'hi16':hi16}

def check():
    e=e_int()
    records=json.loads((data/'profile_witness.json').read_text(encoding='utf8'))
    rows={}
    for name,d in records.items():
        q=verify(d,e)
        assert q==d['bounds']
        assert q['lo16']*100000 < q['hi16']*100000 <= q['lo16']*100001
        code=('equal' if d['fixed'] else 'any')+'-'+str(d['v100'])+'-'+str(d['max'])
        assert code==name
        rows[name]=q
    assert all('any-100-'+str(k) in rows for k in [1,2,10,50,100,200])
    assert all('any-99-'+str(k) in rows for k in [1,2,10,50,100,200])
    # A separate, single-block conic certificate must have a nonempty
    # intersection with the new dynamic-programming interval.
    prior=json.loads((base/'results'/'phase_background.json').read_text(encoding='utf8'))['400']['bounds']['offset']
    assert max(rows['any-100-200']['lo16'],10*prior['lo15']) <= min(rows['any-100-200']['hi16'],10*prior['hi15'])
    # A single partition is strictly better than any other fixed partition.
    top=records['any-99-200']
    chosen=[46,38,33,37,46]
    assert all(s['lengths']==chosen for s in top['mix'])
    second=dual_upper(e,top['fit'],PANELS,99,False,chosen)
    normlo=sum(w*math.isqrt(x*x+y*y) for w,(x,y) in zip(WT,e))
    second_hi=ceildiv(EI*second,normlo)
    print('Excluding the selected lengths gives an upper bound of',second_hi,'scaled by 1e16')
    assert second_hi<top['bounds']['lo16']
    print(len(rows),'receiver fits rigorously bracketed, max relative gap',
          max((u['hi16']-u['lo16'])/u['lo16'] for u in rows.values()))
    return rows
if __name__=='__main__':check()


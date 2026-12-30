"""Convert the finite, rational fit witnesses to integers for checking in Lean.

The projection only constructs a candidate. Its correctness is unnecessary
for validating a bound. Each of the eight moments, the pointwise disk tests
and the two bounds on the weighted objective are checked in Lean.
"""
from pathlib import Path
from fractions import Fraction as Q
import hashlib, json, math, sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'numerics'))
import phase_background as ph

def integer(f):
    assert Q(f).denominator == 1
    return int(f)

def pair(a):
    return '⟨%d,%d⟩' % tuple(a)

def literal(xs):
    return '[\n  '+',\n  '.join(xs)+']'

def length(a):
    return math.isqrt(sum(x*x for x in a))

def make(out):
    out=Path(out)
    out.mkdir(exist_ok=True, parents=True)
    fixed=json.loads((ph.DATA/'phase_background.json').read_text())
    digest=hashlib.sha256((ph.DATA/'field.csv').read_bytes()).hexdigest()
    summary=[]
    for n in (400,200,100):
        ws,earth,terms=ph.inputs(n)
        E=[[integer(c*10**26) for c in a] for a in earth]
        F=[[integer(c*10**29) for c in a] for a in terms['other']]
        W=[integer(w*3*n) for w in ws]
        R=[length(a) for a in E]
        if n==400:
            readings=['⟨%s,%s,%d⟩'%(pair(e),pair(f),r) for e,f,r in zip(E,F,R)]
            (out/'Readings.txt').write_text(literal(readings),encoding='utf8')
        else:
            assert readings[::400//n]==['⟨%s,%s,%d⟩'%(pair(e),pair(f),r) for e,f,r in zip(E,F,R)]
        for key,names in ph.TESTS.items():
            if not names: continue
            w=fixed[str(n)]['witness'][key]
            B=ph.columns(names,terms)
            gram=[[ph.dot(x,y,ws) for y in B] for x in B]
            corr=ph.solveexact(gram,[ph.dot(x,w['direction'],ws) for x in B])
            g=ph.diff(w['direction'],B,corr)
            den=math.lcm(*(v.denominator for a in g for v in a))
            Y=[[integer(c*den) for c in a] for a in g]
            U=max(length(y)+1 for y in Y)
            d=10**14*40000
            fit=dict(zip(names,zip(w['fit'][::2],w['fit'][1::2])))
            beta=[[v*k for v in fit.get(key2,(0,0))] for key2,k in
                zip(('dc','linear','quadratic','other'),(40000*10**26,200*10**26,10**26,40))]
            p='⟨'+key+',⟨'+','.join(map(pair,beta))+'⟩,'+str(d)+','+str(U)+'⟩'
            tests=[]
            moments=[0]*8
            lo=hi=bl=bh=0
            for j,(y,e,f,r,ww) in enumerate(zip(Y,E,F,R,W)):
                t=j*(400//n)-200
                v=[e[0]*d,e[1]*d]
                for k,(a,b) in enumerate(((1,0),(t,0),(t*t,0),f)):
                    v[0]-=a*beta[k][0]-b*beta[k][1]
                    v[1]-=b*beta[k][0]+a*beta[k][1]
                    moments[2*k]+=ww*(a*y[0]+b*y[1])
                    moments[2*k+1]+=ww*(b*y[0]-a*y[1])
                u=length(v)+1
                tests.append('⟨%s,%d⟩'%(pair(y),u))
                lo+=ww*(y[0]*e[0]+y[1]*e[1])
                hi+=ww*u
                bl+=ww*r
                bh+=ww*(r+1)
            for k,name in enumerate(('dc','linear','quadratic','other')):
                if name in names: assert moments[2*k:2*k+2]==[0,0]
            l=lo*10**15//(U*bh)
            h=-((-hi*10**15)//(d*bl))
            a=fixed[str(n)]['bounds'][key]
            assert a['lo15']<=l<=h<=a['hi15'], (l,h,a)
            name=key.capitalize()+str(n)
            obj=dict(name=name,n=n,key=key,d=d,u=U,lo=l,hi=h,baseLo=bl,baseHi=bh,
                     sumLower=lo,sumUpper=hi,beta=beta,scale=den,fit=p)
            (out/(name+'.txt')).write_text(literal(tests),encoding='utf8')
            summary.append(obj)
            print(name,l,h)
    (out/'summary.json').write_text(json.dumps(dict(sha256=digest,cases=summary),indent=2)+'\n',encoding='utf8')
    return summary

if __name__=='__main__':
    make(sys.argv[1] if len(sys.argv)>1 else ROOT/'green-results'/'drift')


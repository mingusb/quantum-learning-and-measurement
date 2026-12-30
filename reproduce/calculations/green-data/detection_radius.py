"""Check the uniform-error thresholds by exact integer arithmetic.

Use the candidate support indices and positive weights, not a numerical solver.
Any positive weights give a valid lower bound via the normal equations.
"""
from fractions import Fraction as Q
from pathlib import Path
import json,math,sys
here=Path(__file__).resolve().parent
flat=(here/'field.csv').is_file()
root=here if flat else here.parent
sys.path.insert(0,str(root/'numerics'))
import phase_background as ph
ph.DATA=here if flat else root/'results'

def pair(z):return '⟨%d,%d⟩'%tuple(z)
def power(z):return sum(x*x for x in z)
def cutoffs():
    support=json.loads((ph.DATA/'detection_radius.json').read_text())
    ws,E,T=ph.inputs(400)
    E=[[int(x*10**26) for x in z] for z in E]
    W=[int(x*1200) for x in ws]
    ref=sum(w*math.isqrt(power(z)) for w,z in zip(W,E))
    assert ref==324465973718708005873165118832
    assert sum(W)==1200
    for tag,k in [('dc',1),('linear',200),('quadratic',40000),('other',10**29)]:
        T[tag]=[[int(x*k) for x in z] for z in T[tag]]
    for key,keys in ph.TESTS.items():
        idx,wt=support[key]
        assert len(idx)==len(wt)>0 and min(wt)>0
        y=[[Q(x) for x in E[i]] for i in idx]
        full=ph.columns(keys,T)
        B=[[[Q(x) for x in v[i]] for i in idx] for v in full]
        gram=[[ph.dot(x,z,wt) for x in B] for z in B]
        beta=ph.solveexact(gram,[ph.dot(v,y,wt) for v in B])
        d=math.lcm(*(a.denominator for a in beta))
        zz=[int(a*d) for a in beta]
        r=ph.diff([[x*d for x in z] for z in E],full,zz)
        assert all(ph.dot(v,[r[i] for i in idx],wt)==0 for v in B)
        u=max(math.isqrt(power(z))+1 for z in r)
        t=ph.dot(y,[r[i] for i in idx],wt)
        assert t>0 and t.denominator==1
        low=int(t)*1200*10**20//((ref+1200)*u*sum(wt))
        high=-((-u*1200*10**20)//(ref*d))
        assert low<=high and high-low<=2, (key,low,high)
        names=dict(zip(keys,zip(zz[::2],zz[1::2])))
        b=','.join(pair(names.get(k,(0,0))) for k in ['dc','linear','quadratic','other'])
        mask='knownOnly' if key=='known' else key
        p='⟨%s,⟨%s⟩,%d,%d⟩'%(mask,b,d,u)
        ids='['+','.join('(%d,%d)'%(i,w) for i,w in zip(idx,wt))+']'
        yield dict(key=key,mask=mask,fit=p,ids=ids,lo=str(low),hi=str(high))
def check():
    for r in cutoffs():
        name=r['key'].capitalize()
        s=((here if flat else root/'proofs')/('ReceiverDecisionCutoff'+name+'.lean')).read_text(encoding='utf8')
        assert 'def fit'+name+' : FitData := '+r['fit']+'\n' in s
        assert 'def ids'+name+' : List (ℕ × ℕ) := '+r['ids']+'\n' in s
        assert 'Thresholds '+r['mask']+' '+r['lo']+' '+r['hi']+' :=' in s
        print(name,r['lo'],r['hi'])
    print('All six thresholds agree in units of 10^(-20) of the mean amplitude.')
if __name__=='__main__':check()


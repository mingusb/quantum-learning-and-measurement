"""Check the changed source, the fixed controls and the cost of a redesign.

Use python jacobi.py in the same folder as shared_error.py and impact_exact.py.
Requires only the standard library. Use the original field.csv unchanged.
Integer bounds are checked for every interval. Decimal output is for display.
"""
import csv, math, re
from pathlib import Path
from fractions import Fraction as Q
from shared_error import FIT, PAD, BLOCKS, HIGH, LOW, V, check_blocks


def differences():
    folder = Path(__file__).resolve().parent
    path = folder/'field.csv'
    if not path.exists():
        path = folder.parent/'results/field.csv'
    with path.open(encoding='utf8') as f:
        src = list(csv.DictReader(f))
    assert len(src) == 401
    alt = []
    for i in range(200):
        for j in range(2*i,2*i+3):
            sample = [(Q(src[j]['assign_F'+k])-Q(src[j]['emb_F'+k]))*10**70 for k in 'px']
            assert all(x.denominator == 1 for x in sample)
            alt.append(list(map(int,sample)))
    return alt

def bounds(samples, changes):
    scale = 10**15
    beta = 324465973718708005873165118832
    weights = [1,4,1]*200
    mean = [sum(w*d[k] for w,d in zip(weights,changes)) for k in (0,1)]
    assert mean == [290906383860449100000000000,46357795557935731000000000]
    p = q = 0
    calibrated = []
    for (x,y),(a,b) in zip(samples,changes):
        u,v = 1200*a-mean[0],1200*b-mean[1]
        p = max(p,1200**2*(a*a+b*b))
        q = max(q,u*u+v*v)
        x -= FIT[0]
        y -= FIT[1]
        r = math.isqrt(x*x+y*y)+1
        assert r > PAD
        t = scale*(u*x+v*y)
        e = scale*(abs(u)+abs(v))*10**16
        m = (r-PAD)*beta
        n = (r+PAD)*(beta+1200)
        l = min((t-e)//m,(t-e)//n)
        h = max(-((-(t+e))//m),-((-(t+e))//n))
        assert l*m <= t-e and l*n <= t-e and t+e <= h*m and t+e <= h*n
        calibrated.append((a,b,l,h))
    assert (928977*(beta+1200))**2 < p*10**18 < (928978*beta)**2
    assert (224266*(beta+1200))**2 < q*10**20 < (224267*beta)**2
    start = 0
    lower = upper = 0
    summary = []
    for length,lo,hi,_ in BLOCKS:
        end = start+3*length
        a,b = (sum(w*r[k] for w,r in zip(weights[start:end],calibrated[start:end]))
               for k in (2,3))
        assert 0 < a < b
        summary.append([length,a,b])
        lower += V**(2*length)*Q(lo*a,10**11*1200*scale)
        upper += V**(2*length)*Q(hi*b,10**11*1200*scale)
        start = end
    assert start == len(calibrated) == 600
    lower /= HIGH**2
    upper /= LOW**2
    assert Q('0.00172845549') < lower <= upper < Q('0.00172845561')
    return calibrated,summary,lower,upper

FIT_OTHER = (-267004968988364989446225920,41136526655047456882950144)
FIT_FINAL = (-267024716959135208904327168,41135611877071175408418816)


def ceildiv(a,b):
    assert b > 0
    return -((-a)//b)


def radius(new,fit):
    return [math.isqrt((x-fit[0])**2+(y-fit[1])**2)+1 for x,y in new]


def dynamic(new,fit,only_final=False):
    rr = radius(new,fit)
    mass = [0]
    cost = [0]
    durations = [[]]
    table = []
    for j in range(1,201):
        a,b,c = rr[3*j-3:3*j]
        mass.append(mass[-1]+a+4*b+c)
        possible = [0] if only_final else range(j)
        up,i = max((cost[i]+ceildiv((mass[j]-mass[i])**2*99**(2*(j-i)),100**(2*(j-i))),i)
                   for i in possible)
        cost.append(up)
        durations.append(durations[i]+[j-i])
        table.append((a,b,c,mass[-1],up))
    return table,durations[-1]


def refit(new,fit,partition):
    """Round full-precision normalized coefficients, then remove a constant."""
    weights = [1,4,1]*200
    rr = radius(new,fit)
    program = []
    start = 0
    for length in partition:
        end = start+3*length
        size = sum(w*r for w,r in zip(weights[start:end],rr[start:end]))
        for (x,y),r in zip(new[start:end],rr[start:end]):
            num = 99**(2*length)*size
            den = 100**(2*length)*r
            program.append((num*(x-fit[0])//den,num*(y-fit[1])//den))
        start = end
    assert start == len(weights) == len(new)
    mx,my = (sum(w*t[k] for w,t in zip(weights,program)) for k in [0,1])
    program = [(1200*u-mx,1200*v-my) for u,v in program]
    assert all(sum(w*t[k] for w,t in zip(weights,program))==0 for k in [0,1])
    dot = sum(w*(x*u+y*v) for w,(x,y),(u,v) in zip(weights,new,program))
    start = 0
    cuts = []
    for length in partition:
        end = start+3*length
        power = max(u*u+v*v for u,v in program[start:end])
        cost = ceildiv(power*100**(2*length),99**(2*length))
        cuts.append((length,power,cost))
        start = end
    assert dot>0 and all(r>0 for _,r,_ in cuts)
    return dot,program,cuts,Q(dot**2,sum(c for n,p,c in cuts))


def analysis():
    samples,refhi = check_blocks()
    changes = differences()
    marks,summary,lower,upper = bounds(samples,changes)
    new = [(x+u,y+v) for (x,y),(u,v) in zip(samples,changes)]
    tab,durations = dynamic(new,FIT_OTHER)
    final,_ = dynamic(new,FIT_FINAL,True)
    assert durations == [46,38,33,37,46]
    dot,program,cuts,better = refit(new,FIT_OTHER,durations)
    dot1,program1,cuts1,better1 = refit(new,FIT_FINAL,[200])
    fixed_min = (Q('1.00172845549')*LOW*(refhi-1200))**2
    fixed_max = (Q('1.00172845561')*HIGH*refhi)**2
    ratio1 = fixed_min/tab[-1][-1], fixed_max/better
    ratio2 = fixed_min/final[-1][-1], fixed_max/better1
    assert Q('0.9999991075') < ratio1[0] <= ratio1[1] < Q('0.9999991097')
    assert Q('6.48280118') < ratio2[0] <= ratio2[1] < Q('6.48280121')
    assert better <= tab[-1][-1] and better1 <= final[-1][-1]
    return locals()


def compare_lean(d):
    folder = Path(__file__).resolve().parent
    if not (folder/'ReceiverJacobiData.lean').is_file():
        folder = folder.parent/'proofs'
    if not (folder/'ReceiverJacobiData.lean').is_file():
        return
    def vectors(name, label):
        s = (folder/('ReceiverJacobi'+name+'.lean')).read_text('utf8')
        rows = s.split(label,1)[1].split(':=',1)[1].split('[',1)[1].split(']',1)[0]
        return [int(t) for t in re.findall(r'-?\d+',rows)]
    def flat(rows):
        return [v for row in rows for v in row]
    assert vectors('Data','def entries') == flat(d['marks'])
    assert vectors('Data','def limits') == flat([r[1:] for r in d['summary']])
    assert vectors('Dynamic','def cert') == flat(d['tab'])
    assert vectors('End','def endRadii') == flat([r[:3] for r in d['final']])
    assert vectors('Other','def fiveDesign') == flat(d['program'])
    assert vectors('Final','def oneDesign') == flat(d['program1'])
    for module,name,suffix in [('Other','five',''),('Final','one','1')]:
        cuts = [tuple(r)+(0,) for r in d['cuts'+suffix]]
        assert vectors(module,'def '+name+'Cuts') == flat(cuts)
        src = (folder/('ReceiverJacobi'+module+'.lean')).read_text('utf8')
        assert 'def '+name+'Dot : ℕ := '+str(d['dot'+suffix])+'\n' in src
        assert 'def '+name+'Cost : ℕ := '+str(sum(s[2] for s in cuts))+'\n' in src
    for module,fit,name,cap,table in [('Dynamic',FIT_OTHER,'refitted','cap','tab'),
                                        ('End',FIT_FINAL,'fitEnd','capEnd','final')]:
        src = (folder/('ReceiverJacobi'+module+'.lean')).read_text('utf8')
        fields = str(fit[0])+','+str(fit[1])
        assert 'def '+name+' : Point := ⟨'+fields+'⟩' in src
        assert 'def '+cap+' : ℕ := '+str(d[table][-1][-1])+'\n' in src
    print('The difference, projection and timing tables match the Lean inputs.')


if __name__ == '__main__':
    results = analysis()
    compare_lean(results)
    print('Slope change with nominal controls, percent',
          float(100*results['lower']),float(100*results['upper']))
    p,q = results['ratio1']
    print('Cost of using unchanged controls, ppm',float(10**6*(1-q)),float(10**6*(1-p)))
    p,q = results['ratio2']
    print('Gain over the best final readout',float(p),float(q))


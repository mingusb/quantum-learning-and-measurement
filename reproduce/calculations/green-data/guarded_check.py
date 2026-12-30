"""Verify the protected-memory design with integers and outward rounding.

Requires only Python 3 and the saved witness. Field units, time weights and
the unprotected-memory comparison are imported from profile_check.  The
generating fit and control settings need not be accurate. Their validity is
checked here against the input decimals. Never regenerate a witness to check it.
"""
from math import isqrt
from fractions import Fraction as Q
import csv, json
from locations import data
from profile_check import e_int, WT, E_SCALE, EI, DEN, ceildiv, rootup, verify

A, B = 199, 9801   # loss ratio (1-v^2)/v^2 = A/B
SCALE = 10**28

def check(ok):
    if not ok:
        raise ArithmeticError('protected-memory certificate failed')

def upper_arc(d, hint):
    """Upper bound on the squared response in integer field units.

    The hint proposes a positive S=sum_i d_i b_i. Construct rational
    weights p_i from that hint and round the tangent upper bound at p up.
    Valid for every positive proposal, not just a stationary point.
    """
    check(type(hint)==int and hint>0)
    quant=10**23
    speed=A*hint
    strengths=[]
    U=0
    for x in d:
        check(x>0)
        if (A+B)*x>=speed:
            h=quant
        else:
            disc=speed*speed-4*A*B*x*x
            h=(quant*2*B*x)//(speed+isqrt(disc))
        check(h>0)
        strengths.append(h)
        U+=x*h
    # p_i=x*h/U. The two formulas meet at p_i=A/(A+B).
    P2=SCALE
    largest=0
    for x,h in zip(d,strengths):
        amp=x*h
        if (A+B)*amp>=A*U:
            P2=ceildiv(P2*B,A+B)
            coefficient=ceildiv(U*U,h*h)
        else:
            P2=ceildiv(P2*(U-amp),U)
            coefficient=ceildiv(U*U*x*B,A*h*(U-amp))
        largest=max(largest,coefficient)
    return ceildiv(largest*P2,SCALE)

def verify_all(e,fit,hints,save=False):
    check(len(fit)==2 and all(type(x)==int for x in fit))
    check(len(hints)==200 and all(len(row)==200-i for i,row in enumerate(hints)))
    norms=[w*rootup((x-fit[0])**2+(y-fit[1])**2) for (x,y),w in zip(e,WT)]
    d=[sum(norms[i:i+3]) for i in range(0,600,3)]
    top=[0]
    unique=None
    other=None
    for j in range(1,201):
        u=[top[i]+upper_arc(d[i:j],hints[i][j-i-1]) for i in range(j)]
        top.append(max(u))
        if j==200:
            unique=u[0]
            other=max(u[1:])
    return top[-1],unique,other

def lower(e,vectors,save=False):
    """Center the proposed b_i h_ij exactly before choosing each b_i."""
    check(len(vectors)==600 and all(len(a)==2 and all(type(x)==int for x in a) for a in vectors))
    r=[sum(w*u[k] for w,u in zip(WT,vectors)) for k in (0,1)]
    H=DEN*10**18
    Z=[(DEN*x-r[0],DEN*y-r[1]) for x,y in vectors]
    check(all(sum(w*u[k] for w,u in zip(WT,Z))==0 for k in (0,1)))
    R=[max(x*x+y*y for x,y in Z[i:i+3]) for i in range(0,600,3)]
    check(0<min(R) and max(R)<=H*H)
    P2=SCALE
    for rr in R:
        P2=P2*H*H*B//(H*H*B+A*rr)
    numerator=sum(w*(x*a+y*b) for w,(x,y),(a,b) in zip(WT,e,Z))
    check(numerator>0 and P2>0)
    if save:
        with (data/'guarded_controls.csv').open('w',newline='',encoding='utf8') as f:
            o=csv.writer(f)
            o.writerow(['panel','time_s','weight_over_1200','strength_b','h_plus','h_cross',
                        'z_plus_numerator','z_cross_numerator','z_denominator'])
            for j,(a,b) in enumerate(Z):
                i=j//3
                radius=R[i]**.5
                o.writerow([i+1,500*i+250*(j%3),WT[j],radius/H,a/radius,b/radius,a,b,H])
    return numerator*numerator*P2//(H*H*SCALE), P2/SCALE, max(R)/(H*H)

def simple(e,nhigh):
    """Independent analytic construction with the same axis in each panel."""
    points=[[sum(w*v[k] for w,v in zip(WT[j:j+3],e[j:j+3])) for k in (0,1)] for j in range(0,600,3)]
    total=[sum(x[k] for x in points) for k in (0,1)]
    rs=[sum((200*x[k]-total[k])**2 for k in (0,1)) for x in points]
    V=sum(rs)
    check(max(rs)*B*1000 < 751*A*V and min(rs)>0)
    P2=SCALE
    for u in rs:
        P2=(P2*V)//(V+u)
    ratio2=Q(V*B*P2,200**2*A*nhigh**2*SCALE)
    check(ratio2>Q('0.0019783825688')**2)
    return {'lower':(float(ratio2))**.5,'max_b2':max(rs)*B/(A*V),'P':(P2/SCALE)**.5,
            'V':V/(1200*E_SCALE)**2}

def plane(e,fit,vectors,protected,radius,k,sign,U):
    """Exclude one closed cone outside the box by a feasible fixed design."""
    if not protected:
        # Make the four supporting planes from the exact field directly.
        # The table of proposed controls is needed only for protected calls.
        vectors=[]
        for t in e:
            x,y=[t[i]-fit[i]-(sign*radius if i==k else 0) for i in (0,1)]
            h=rootup(x*x+y*y)
            vectors.append([x*10**26//h,y*10**26//h])
    check(len(vectors)==600 and all(len(v)==2 and all(type(x)==int for x in v) for v in vectors))
    cuts=[200] if protected else [46,38,33,37,46]
    H=max(10**26,rootup(max(x*x+y*y for x,y in vectors)))
    value=0
    grad=[0,0]
    start=0
    for n in cuts:
        end=start+3*n
        if protected:
            P2=SCALE
            for j in range(start,end,3):
                r=max(x*x+y*y for x,y in vectors[j:j+3])
                check(r>0 and r<=H*H)
                P2=P2*B*H*H//(B*H*H+A*r)
        else:
            P2=SCALE*B**n//(A+B)**n
        # Retain the rounded coefficient even for differentiation,
        # so the result is a tangent to a genuine lower quadratic.
        g=[-sum(WT[j]*vectors[j][i] for j in range(start,end)) for i in (0,1)]
        signal=sum(WT[j]*sum((e[j][i]-fit[i])*vectors[j][i] for i in (0,1))
                   for j in range(start,end))+sign*radius*g[k]
        value+=P2*signal**2
        for i in (0,1):
            grad[i]+=2*P2*signal*g[i]
        start=end
    check(sign*grad[k]>abs(grad[1-k]))
    margin=value-radius*abs(grad[1-k])-U*SCALE*H*H
    check(margin>0)
    return margin/(U*SCALE*H*H)

def locate(e,z,one,other,lsq,old,nhigh):
    from profile_check import dual_upper
    w=json.loads((data/'localization.json').read_text(encoding='utf8'))
    check(len(w)==2)
    details=[]
    for protected in (0,1):
        f=w[protected]['fit']
        R=E_SCALE//(10**6 if protected else 10**10)
        check(len(f)==2 and all(type(x)==int for x in f))
        check(all(sum((t-a)**2 for t,a in zip(sample,f))>2*R*R for sample in e))
        if protected:
            check(f==z['fit'])
            U,V,L=one,other,isqrt(lsq)
        else:
            U=dual_upper(e,f,200,99,False)**2
            V=dual_upper(e,f,200,99,False,[46,38,33,37,46])**2
            nlow=sum(wt*isqrt(x*x+y*y) for (x,y),wt in zip(e,WT))
            L=old['lo16']*nlow//EI
        check(U>V>0 and L>0)
        margin=L-rootup(V)-DEN*rootup(2*R*R)
        check(margin>0)
        faces=w[protected]['corners']
        check(len(faces)==4)
        excess=[plane(e,f,faces[idx],protected,R,idx//2,(-1,1)[idx%2],U) for idx in range(4)]
        details.append({'protected':bool(protected),'radius':R/E_SCALE,
                        'minimum_relative_cone_margin':min(excess),
                        'normalized_minimum_margin_to_other_schedules':margin/nhigh})
    return details

def confirm(save=False):
    e=e_int()
    z=json.loads((data/'guarded_witness.json').read_text(encoding='utf8'))
    nlow=sum(w*isqrt(x*x+y*y) for (x,y),w in zip(e,WT))
    nhigh=sum(w*rootup(x*x+y*y) for (x,y),w in zip(e,WT))
    lsq,vsq,bmaxsq=lower(e,z['vectors'],save)
    upper,one,other=verify_all(e,z['fit'],z['raw'])
    check(other<lsq<=one==upper)
    unit=10**17
    lo=unit*isqrt(lsq)//nhigh
    hi=ceildiv(unit*rootup(upper),nlow)
    alt=ceildiv(unit*rootup(other),nlow)
    check(0<alt<lo<=hi and hi-lo<100)
    legacy=json.loads((data/'profile_witness.json').read_text(encoding='utf8'))
    q=legacy['any-99-200']
    check(q['max']==200 and q['v100']==99 and not q['fixed'])
    old=verify(q,e)
    lp=locate(e,z,one,other,lsq,old,nhigh)
    low_ratio=Q(lo*EI,unit*old['hi16'])**2
    high_ratio=Q(hi*EI,unit*old['lo16'])**2
    check(Q('1.0427779')<low_ratio<=high_ratio<Q('1.0427781'))
    result={'scale':unit,'lower':lo,'upper':hi,'upper_if_any_cut':alt,
            'precision_gain_over_best_unprotected':[float(low_ratio),float(high_ratio)],
            'P_lower':vsq**.5,'max_b':bmaxsq**.5,'arcs':20100,'simple':simple(e,nhigh),'localization':lp}
    if save:
        (data/'guarded.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
    return result

if __name__=='__main__':
    print(json.dumps(confirm(True),indent=2))


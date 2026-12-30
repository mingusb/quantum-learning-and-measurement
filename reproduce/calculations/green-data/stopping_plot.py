"""The three-call level sets and the limiting decision power."""
import math,csv,json
import numpy as np
from math import sqrt,cos,sin,exp,pi,hypot
from figures import Plot,ink,sea,clay,slate,light,lilac,grey
from locations import data
from stopping import decision_three

def local_coef(p,t):
    a=1-p
    return sqrt(4*a*a+a*t)+sqrt(p*p+p*(sqrt(p)+sqrt(1-t))**2)

def t_opt(p):
    # Derivative of the strictly concave limiting objective on the segment.
    if p==0:return 1.
    if p==1:return 0.
    def diff(t):
        x=(1-t)/p
        return 0.5/sqrt(4+t/(1-p))-(1+1/sqrt(x))/(2*sqrt(2+x+2*sqrt(x)))
    if diff(0)<=0:return 0.
    l,r=0.,1.
    for i in range(48):
        m=(l+r)/2
        if diff(m)>0:l=m
        else:r=m
    return (l+r)/2

def exact_contrast(p,t,g):
    # Two pure states, real pair of Kraus operators, independent new qubit per block.
    a=1-p
    e=2*sin(g/2)**2
    assert e*t<=a and e*(1-t)<=p
    stop=np.diag([sqrt(max(0.,(2*a-e*t)/(2-e))),sqrt(t)])
    go=np.diag([sqrt(max(0.,(2*p-e*(1-t))/(2-e))),sqrt(1-t)])
    assert np.max(abs(go.T@go+stop.T@stop-np.eye(2)))<1.e-12
    def output(v):
        c,s=cos(v*g/2),sin(v*g/2)
        rot=np.array([[c,-s],[s,c]])
        first=rot[:,0]
        return np.kron(stop@first,rot@first),np.kron(rot@go@first,first)
    x,y=output(1),output(-1)
    # Direct trace distance of the two states with the ending flag retained.
    return .5*sum(sum(abs(np.linalg.eigvalsh(np.outer(i,i)-np.outer(j,j)))) for i,j in zip(x,y))

def fi_three(p):
    # Work with the ordered matrix products and tangent vectors,
    # measuring the stopped or continuing qubit and both fresh signs.
    ref=np.array([1.,0.])
    D=np.array([[0.,-.5],[.5,0.]])
    signs=np.array([[1.,1.],[1.,-1.]])/sqrt(2.)
    go=np.diag([sqrt(p),1.])
    stop=np.diag([sqrt(1-p),0.])
    A=go@ref
    e=stop@ref
    val=0.
    for u,v in ((np.kron(e,ref),np.kron(stop@D@ref,ref)+np.kron(e,2*D@ref)),
                (np.kron(A,ref),np.kron(D@A+go@D@ref,ref)+np.kron(A,D@ref))):
        z=np.kron(signs,signs)
        amp,da=z@u,z@v
        mask=abs(amp)>0
        val+=4*np.sum(da[mask]**2)
    return val

def make():
    result=decision_three()
    peak=result['p']
    ps=np.unique(np.r_[np.linspace(0,1,401),peak])
    rows=[]
    for p in ps:
        t=t_opt(p)
        d=local_coef(p,t)
        info=5+2*sqrt(p)-2*p
        g=.0001
        empirical=exact_contrast(p,t,g)/g
        assert abs(empirical-d)<1.e-5, (p,d,empirical,t)
        if p>0:assert abs(fi_three(p)-info)<1.e-11
        rows.append((p,info,t,d,empirical))
    assert abs(max(r[3] for r in rows)-result['slope'])<1.e-12
    assert max(rows,key=lambda r:r[3])[0]==peak and max(rows,key=lambda r:r[1])[0]==.25
    with (data/'three_call.csv').open('w',newline='',encoding='utf8') as f:
        w=csv.writer(f)
        w.writerow(['continuation_probability','phase_information','stop_vertical_probability',
                    'limiting_T_per_half_separation','direct_T_per_half_separation_at_1e-4'])
        w.writerows(rows)
    print('Maximum difference from local limit at half separation 0.0001',
          max(abs(x[3]-x[4]) for x in rows))
    draw(rows,peak,result['slope'])

def draw(rows,peak,coef):
    P=Plot('stopping.pdf',490,255,'A stopping measurement improves both tasks, with different optimal probabilities')
    def title(x,y,k,name):
        P.label(x,y,k,11,sea,bold=True)
        P.label(x+16,y,name,10,ink,bold=True)
    title(1,242,'a','Three calls with one reset')
    P.label(488,242,'Both paths use one single call and one pair.',8.1,slate,'right')
    # Completion of a coherent interval is marked by a measurement at the right tip.
    def block(x,y,w,txt,col,fg):
        P.box(x,y,w,17,col)
        P.label(x+w/2,y+5,txt,8.7,fg,'mid',True)
    col1,col2='#DBF0EB','#F7EAE1'
    block(6,198,75,'Call 1',grey,ink)
    P.line(81,206.5,93,206.5,slate,1.1)
    block(93,198,51,'Filter',ink,'#FFFFFF')
    P.stroke([(144,206.5),(157,206.5),(157,221),(171,221)],slate,1.1)
    P.stroke([(157,206.5),(157,192),(171,192)],slate,1.1)
    P.label(176,218,'Stop  (1 – p)',8.4,ink,bold=True)
    P.label(176,189,'Continue  (p)',8.4,ink,bold=True)
    block(254,212.5,47,'Reset',grey,slate)
    block(310,212.5,173,'Calls 2 and 3',col2,clay)
    block(254,183.5,83,'Call 2',col1,sea)
    block(346,183.5,47,'Reset',grey,slate)
    block(402,183.5,81,'Call 3',col2,clay)
    P.line(1,171,489,171,light,.65)
    title(1,155,'b','Gain over declared durations')
    title(255,155,'c','Decision success for many calls')
    X=lambda t:31+194*t
    Y=lambda t:32+9.7*t
    U=lambda t:283+199*t/2.5
    V=lambda t:32+198*(t-.5)
    for r in (0,2,4,6,8,10):
        P.line(X(0),Y(r),X(1),Y(r),light,.55)
        P.label(26,Y(r)-2.7,str(r)+'%',8,slate,'right')
    for v in (.5,.6,.7,.8,.9,1.0):
        P.line(U(0),V(v),U(2.5),V(v),light,.55)
        P.label(278,V(v)-2.7,'%.1f'%v,8,slate,'right')
    for x in (0,.2,.4,.6,.8,1.):
        P.label(X(x),19.8,'%g'%x,8,slate,'mid')
        P.label(U(x*2.5),19.8,'%g'%(2.5*x),8,slate,'mid')
    P.label(X(.5),4,'Probability of continuing, p',8.8,ink,'mid')
    P.label(U(1.25),4,'Scaled phase separation, z',8.8,ink,'mid')
    for i,base,col,p0,z in ((1,5,sea,.25,10),(3,sqrt(5),clay,peak,100*(coef/sqrt(5)-1))):
        P.stroke([(X(r[0]),Y(100*(r[i]/base-1))) for r in rows],col,1.9)
        P.line(X(p0),Y(0),X(p0),Y(z),col,.8,(2.5,2))
        P.dot(X(p0),Y(z),col,2.9)
    P.label(X(.25),Y(10)+7,'p = 0.250',8.1,sea,'mid',True)
    P.label(X(.50),Y(10)+6,'Information',8.1,sea,bold=True)
    P.label(X(peak)-14,Y(3.2)+12,'p = 0.439',8.1,clay,bold=True)
    P.label(X(.236),Y(3.2)+12,'Contrast',8.1,clay,'right',True)
    P.line(U(0),V(.5),U(2.5),V(.5),clay,1.5,(4.5,2))
    P.label(U(2.5)-2,V(.5)+6,'Declared duration',8.1,clay,'right',True)
    succ=lambda z:.5*(1+sqrt(1-exp(-z*z)))
    P.stroke([(U(t),V(succ(t))) for t in np.linspace(0,2.5,300)],sea,1.9)
    P.line(U(1),V(.5),U(1),V(succ(1)),sea,.8,(2.5,2))
    P.dot(U(1),V(succ(1)),sea,3)
    P.label(U(1)+7,V(succ(1))-7,'0.898',8.7,sea,bold=True)
    P.label(U(2.5)-2,V(1.0)+5,'Stopping allowed',8.1,sea,'right',True)
    P.end()

if __name__=='__main__':make()


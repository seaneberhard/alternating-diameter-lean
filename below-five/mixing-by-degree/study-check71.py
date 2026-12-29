#!/usr/bin/env python3
"""Numerical witnesses for the alternating diameter argument.

Only the standard library is needed. Every comparison uses separate upper
and lower integer endpoints. No binary floating point, C++ or optimisation
routines are used by the checker. Run python3 study-check71.py.
"""
from decimal import Decimal, getcontext
from pathlib import Path
from functools import lru_cache as cache
import csv

if not __debug__: raise RuntimeError("please run without -O")
HERE = Path(__file__).resolve().parent
getcontext().prec = 250
Q = 10**105

def num(x):
    if isinstance(x,I): return x
    if isinstance(x,int): return I(x*Q,x*Q)
    assert isinstance(x,str),type(x)
    r=Decimal(x)
    assert -30<=r.as_tuple().exponent<=0 and len(r.as_tuple().digits)<46
    v=int(r*Q)
    return I(v,v)
def ceildiv(a,b):return -((-a)//b)
class I:
    __slots__='l','h'
    def __init__(self,l,h):
        assert type(l)==type(h)==int and l<=h
        self.l=l;self.h=h
    def __repr__(self):return '[%s,%s]'%(Decimal(self.l)/Q,Decimal(self.h)/Q)
    def __add__(self,x):
        b=num(x);return I(self.l+b.l,self.h+b.h)
    __radd__=__add__
    def __neg__(self):return I(-self.h,-self.l)
    def __sub__(self,x):return self+(-num(x))
    def __rsub__(self,x):return num(x)+(-self)
    def __mul__(self,x):
        b=num(x);a=self
        v=[a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h]
        return I(min(v)//Q,ceildiv(max(v),Q))
    __rmul__=__mul__
    def __truediv__(self,x):
        b=num(x);assert b.l>0
        a=self
        return I((a.l*Q)//(b.h if a.l>=0 else b.l),ceildiv(a.h*Q,b.l if a.h>=0 else b.h))
    def __rtruediv__(self,x):return num(x)/self
    def __pow__(self,n):
        assert type(n)==int and n>=0
        if n==0:return num(1)
        if n==1:return self
        z=self**(n//2)
        return (z*z)*self if n%2 else z*z
    def __lt__(self,x):return self.h<num(x).l
    def __le__(self,x):return self.h<=num(x).l
    def __gt__(self,x):return self.l>num(x).h
    def __ge__(self,x):return self.l>=num(x).h
    def __eq__(self,x):return self.l==self.h==num(x).h==num(x).l
    def __hash__(self):return hash(self.l)
    def upper(self):return I(self.h,self.h)
    def lower(self):return I(self.l,self.l)

def maximum(*args):
    v=list(map(num,args))
    return I(max(x.l for x in v),max(x.h for x in v))
def minimum(*args):return -maximum(*[-num(x) for x in args])
def interval_fun(x,f):
    # Decimal.ln, exp and sqrt correctly round. Neighbouring decimals
    # enclose the result. Inputs here have at most 220 significant digits.
    a=num(x)
    assert max(abs(a.l),abs(a.h))<10**220,(a,f)
    l=f(Decimal(a.l)/Q).next_minus()
    h=f(Decimal(a.h)/Q).next_plus()
    # Multiplication by a power of 10 is exact.
    return I(int(l*Q)-1,int(h*Q)+1)
@cache(None)
def ln(x):assert num(x)>0;return interval_fun(x,Decimal.ln)
@cache(None)
def exp(x):return interval_fun(x,Decimal.exp)
@cache(None)
def root(x):return interval_fun(x,Decimal.sqrt)
def log2(x):return ln(x)/ln(2)
@cache(None)
def ladder(a,x):return exp(ln(a)*x)
def fmt(x,k=8):
    x=num(x);m=ceildiv(x.h*10**k,Q)
    return str(Decimal(m).scaleb(-k))
def rows(k):
    with (HERE/('study-'+k+('57' if k in ['first','last'] else '71')+'.csv')).open(newline='') as f:
        yield from csv.reader(f)
D=num
X=D('.036');Xplus=D('.0361');BETA=D('.57');PER=D('.511')
CHI=D('.065');R1=D('.009');R2=D('.519');Y0=D('.0000003');TOP=D('.1948')
def getr(l,j):return D('2.01')*l**j+D('3.01')
def getall(l,j):return D('2.33')*l**j+D('2.42')

# Training a common pool of input letters. Any partition gives
# an upper bound for this integral. Choose rational endpoints.
@cache(None)
def cuts(delta,t):
    u=delta-PER
    assert u>0 and 0<=t<=128
    A=D('.500001');B=0;out=[(D(0),A,B)]
    for b in range(2,t+3):
        a=maximum(0,1-delta-(b-2)*u)
        if a>=A:break
        h=((b*b-B)/(A-a)).upper()
        if h<=out[-1][0]:break
        A=a;B=b*b
        out.append((h,A,B))
    return out

def pool(delta,t,alpha):
    g=t*(delta-PER)-(1-delta)
    z=2*alpha
    assert z+g>0
    H=(D('1.0002')*((t+2)**2/(z+g)+(4/z if g>0 else 0))).upper()
    out=cuts(delta,t)
    C=D(0)
    for j,(h,a,B) in enumerate(out):
        if H<=h:break
        end=minimum(H,out[j+1][0]) if j+1<len(out) else H
        C+=a*(end-h)
        if B:C+=B*ln(end/h)
    return C

def low(stage,RATIO):
    nsteps=0;cols=[];states=None
    rho=D('.42996')
    fee_peak=0
    assert rho<minimum(1-BETA,D('.5')-D('1.5')*Xplus)
    for line,fields in enumerate(rows(stage),1):
        if fields[0]=='column':
            assert states is None
            delta,G=map(D,fields[1:])
            assert D('.955')<=delta<=1 and G>1
            if cols:assert cols[-1][0]<delta and cols[-1][1]>G
            cols.append((delta,G));H=G*RATIO;states={0:(D(1),D(1))}
            continue
        if fields[0]=='end':
            assert len(states)>1
            assert ln(sout)<H*ln(c)
            states=None;continue
        if line%1000==0:print('Now checking',stage,line,flush=True)
        i,u,M,V,t,a0,N,d=map(int,fields[:8])
        l=D(fields[8]);m=int(fields[9])
        c,sout,z,xi,alpha,gamma,overlap=map(D,fields[10:])
        assert (t,a0) in {(0,0),(1,0),(1001,0)}
        assert i not in states and 1<c<D('4.401') and 3<sout<10**30
        b,sv=states[u];bm,s=states[M]
        bv,r=states[V]; p=minimum(bm/2,c-z)
        assert bv<c and 0<z and z<D('.4') and p>0 and p<=bm/2
        assert c>=p+z-D('1e-20')
        assert sv<getr(l,N)
        if stage=='first':
            assert u==0 and N==1 and d==0
            req=2*(ladder(17,1/G)-1)
            reserve=xi
        else:
            assert d==0 and l==D('1.415') and 1<=N<=100
            req=(ladder(getr(l,N),1/G)*ladder(b,-RATIO)-1)/N+D('.00001')
            reqall=(ladder(getall(l,N),1/G)*ladder(b,-RATIO)-1)/N+D('.00001')
            reserve=maximum(xi,reqall+D('.000001'))
        assert req<xi<D('.2'),(line,req,xi)
        y=minimum(bv,bv+bm/2-c+z)
        x=Xplus+D('.00003')
        a=D('.5')-x
        assert overlap==0 or 0<overlap<1
        assert 0<gamma<CHI and y>4*z
        if overlap==0:
            M0=D(2)
            rho=D('.42996')
        else:
            assert z>c-bv
            assert gamma<minimum(CHI*bv/2,(1-BETA-D('.001'))*overlap*z,
                                    (1-BETA-D('.001'))*(z-(c-bv)))
            rho=minimum(1-3*x-(1-x)*overlap/2,1-3*x-(BETA-3*x)*overlap)-D('.0005')
            M0=2*(rho+BETA)+D('.0004')
        assert rho>0 and M0>=2
        assert a*(y-4*z)+CHI*bv>M0*z
        assert a*(y-4*z)+(1-x)*z>M0*z
        assert a*(y-2*z)>M0*z
        assert (1-x)*y-D('.500001')*p>M0*z
        em=(1+CHI)*bm-2*p
        limits=[]
        for j in range(2,7):
            if j*em/2>(M0-1+x)*z:limits.append(root(j)*s)
        assert limits
        theta=exp((ln(minimum(*limits)+D('1.419'))-H*ln(bm))/G)-1
        assert theta>0
        assert D(0)<alpha<D('.2')
        if t>=1000:
            t-=1000
            C=pool(delta,t,alpha)
        else:
            assert 0<=a0<=t
            if t:
                beta=delta-PER-(1-delta+D('.00005'))/t
                assert 0<beta<D('.5')
            else:
                assert delta==1;beta=D(1)
            Bstar=maximum(0,1-delta-a0*(delta-PER))+a0*beta
            Astar=D('.500001')-Bstar
            assert Astar>0
            a=D('.9999')*alpha
            if Astar<=2*a:
                C=D('1.000002')/a
            else:
                assert Astar>2*a
                C=4+4*ln(Astar/(2*a))+2*Bstar/a
            C+=D('.500001')*t/(D('.9999')*beta)
        price=theta+(1+t)*(ladder(D('1.415'),1/G)-1)+xi*(1+C)+D('2.015')*(c-p)*reserve
        fee_peak=maximum(fee_peak,price)
        assert price<D('.998'),(line,price)
        assert rho*z>(2*alpha+D('.000005'))*p+2*gamma
        assert m>=2 and m%2==0
        assert m*gamma>((1+CHI)*c-bv)
        assert (m+1)*CHI*bv>(1+CHI)*(c-bv)
        assert (D('.999')*sout)**2>(m+2)*r*r+D('1.2075')*m
        states[i]=(c,sout)
        nsteps+=1
    assert states is None and (cols[-1][0]==1 or stage=='first')
    assert cols[0][0]==D('.955')
    print(stage,len(cols),'columns,',nsteps,'promotions, largest fee <=',fmt(fee_peak,12))
    return cols

def joint():
    P=low('first',R1);T=low('last',R2)
    assert len(P)==1 and P[0][1]==800
    h=T[-1][1];Z=R2*h;F=800*R1
    assert h-maximum(0,F-Z)>D('5.333') and Z>D('4.35')
    assert h>D('8.39') and h<D('8.4') and F>Z
    assert D('2.001')*D('2.0003')<D('2.01')**2
    assert D('3.09')**2<10*D('.955')
    assert D('2.001')*D('2.7051')<D('2.33')**2 and 1+root(2)<D('2.42') and D('1.415')**2>D('2.001')
    I=sum((maximum(y,D('.955'))-maximum(x,D('.955')))/G for (x,G),(y,_) in zip(T,T[1:]))
    assert I<(1+R2)*X
    extra=D('.0000002')+(800-h+maximum(0,F-Z))*D('.0000005')+D('.000000021')
    assert extra<D('.0005')
    S=D('1.0455')+h*((1+R2)*X-I)
    print('Final G',fmt(h,6),'integral >=',str(Decimal(I.l//10**93).scaleb(-12)),'radius <=',fmt(S,12))
    return S+D('.955'),S

@cache(None)
def routes():
    s=root(2)
    f=[(1+s)*s**j-s for j in range(129)]
    table={}
    for r in rows('route'):
        e,alpha=map(D,r)
        assert 0<e<1 and alpha>0 and e not in table
        weights=[ladder(t,-alpha) for t in f]
        Z=sum(weights)
        p=[x/Z for x in weights]
        for j,x in enumerate(p):assert x*(j+1)<1
        H=-sum(x*log2(x) for x in p)
        assert D('1.00000001')<e*H<D('1.000001'),(e,alpha,e*H)
        table[e]=1+e*(log2(root(3))+sum(x*log2(t) for x,t in zip(p,f)))
    print("Verified",len(table),"finite routing codes")
    return table

# Harmonic sums, with lower and upper endpoints at scale Q
sums=[[0] for _ in range(5)]
for h in range(1,5):
    for j in range(1,20001):
        sums[h].append(sums[h][-1]+Q//(j**h))
def sumlog(p,m,n):
    def S(j):
        b=sums[j][n]-sums[j][m]
        return p**j*I(b,b+n-m)/j
    z=S(1)+S(2)+S(3)
    return I((z+S(4)).l,(z+S(4)/(1-p/(m+1))).h)
@cache(None)
def schedule(k,R):
    assert 0<=k<100
    delays=[]
    r=D(0)
    for j in range(96,-1,-1):
        b=j*(D('.51')+D('.03')*(k//5))/ln(R)+D('.1')+D('.2')*(k%5)
        n=b.l//Q
        assert n==b.h//Q and 0<=n<=100
        delays.append(n)
    return delays

def rate(x,H,beta,k,m,R,d,kind,s):
    assert 2<=m and R%2==0 and R>=4 and m*R<=20000 and 0<=d<=5000
    assert D('.5')<=beta<=D('.83')
    p=H/(2*(beta+D('.00003')))
    A=sumlog(x*D('.99997')/(2*(beta+D('.00003'))),m,m*R).lower()
    U=sumlog(p*D('.99999'),m,m*R).upper()
    assert A>0
    assert 1<s<3
    delays=schedule(k,R)
    base=1/root(R*s)
    for j,n in enumerate(delays):
        u=base**(d+n)
        r2=D('1.0001')*u*u+(0 if j==0 else 2*r2)
    r=root(r2)
    base=exp(-U);w=base**d
    Z=w*(D('.9998')*base**delays[0]+D('.4998')*sum(base**j for j in delays[1:]))
    assert Z>1 and r<10**5
    assert kind==2
    F,G=D('1.733')*r,2*Z/3-D('.001')
    assert G>exp(U),(kind,k,beta,U,d,G)
    assert m*R*(20*r+200000)<10**15
    assert s>1+D('2.415')*m*F*F,(x,k,s,1+D('2.415')*m*F*F)
    return x/(2*A)*ln(s*R/(D('.99999999')**2))
def high():
    start=D('.024')
    guide=routes()
    E={TOP:-ln(TOP)}
    Y=TOP
    counts=[0]*4
    for i,fields in enumerate(rows('high')):
        x=D(fields[0]);ty,k,m,R,d=map(int,fields[1:6])
        beta,y,e,mark,a,s=map(D,fields[6:])
        assert start<=x<Y<=TOP and 1<=ty<=3
        assert ty==2 and x>=D('.024')
        assert Y<=y<=D('.361') and beta==D('.50007')+y/2
        p=(1-y)/4-D('.00015')
        b=e*(y-a)
        assert y/2>a>0 and b<D('.1') and 2*a+b<x and a+b<p
        assert 7*a+4*b<1
        assert 9*a+4*b<1 and y*D('1.0001')<minimum(4*p,6*(p-b))
        assert 2*a+2*b+D('1.501')*y<1
        fixed=a/2+guide[e]*(y-a)+(E[y] if y<=TOP else -ln(y))
        assert Y<=mark<x+D('.001')
        value=maximum(E[Y],fixed,D('.0016')+(E[mark] if mark<=TOP else -ln(mark)))
        price=rate(x,Y,beta,k,m,R,d,ty,s)*ln(Y/x)
        E[x]=(value+price).upper()
        counts[ty]+=1;Y=x
    assert Y==start
    print('Trace phase:',counts[1:],'intervals by type, exponent <=',fmt(E[start],12))
    return E

def check():
    C,Cshort=joint()
    E=high()
    guide=routes()
    q=D('2.734494');p=D('.5')
    def via(b,y):
        assert y<=D('.28') and y<2*(minimum(b,D('.6401'))-D('.00002'))-1
        return q*y-ln(y)
    e=D('.28127')
    assert guide[e]/(1-e)<q
    assert e*D('.28')<D('.083') and D('.28')*D('1.0001')<3*(D('.1798')-D('.083'))
    def route(v,y,e):
        assert v<y and e*y<minimum(v,D('.1'))
        r=(1-y)/4-D('.00015')
        assert y*D('1.0001')<minimum(4*r,6*(r-e*y))
        assert 2*e*y+D('1.501')*y<1
        return guide[e]*y
    def test(name,s,cap):
        print(name,fmt(s,12))
        assert s<D(cap),(name,s,cap)
    test('Initial volume',3+D('.48')/2-ln(D('.48'))+p,'4.48')
    test('Initial pairs',2+D('1.5')*D('.16')-ln(D('.16'))+p,'4.58')
    y=D('.28')
    test('Many fixed',D('2.04')+via(D('.6401'),y)+p,'4.579')
    u=D('.04');w=D('.08')
    test('Two steps',D('2.06')+u/2+route(u,w,D('.45'))+route(w,y,D('.28'))-ln(y)+p,'4.55')
    for st in ['.06 .085 .212','.085 .16 .30']:
        lo,hi,e=map(D,st.split())
        test('Many fixed with credit',2+hi+lo/2+route(lo,y,e)-ln(y)+p,'4.55')
    test('After many fixed',D('1.2802')+D('1.5')*D('.0672')-ln(D('.0672'))+p,'4.5812')
    s0=D('1.3474')
    for row in ['1.3474 .5406 .08115 .0541','1.1353 .53125 .06245 .053',
                '1.1155 .5295 .05895 .0529','1.1119 .5287 .05738 .0526']:
        s,b,y,a=map(D,row.split())
        assert s0==s
        if b==D('.5295'):
            test('Credit, third test',s+D('.010')+route(D('.020'),y,D('.33'))-ln(y)+p,'4.58')
            s=D('1.0825')
        if b==D('.5287'):
            assert s==D('1.059')+D('.0529')
            v,t,u=D('.006'),D('.0162'),D('.04')
            e=D('.28127')
            test('Credit, fourth test, two steps',D('1.059')+t+v/2+route(v,t,e)+route(t,y,e)-ln(y)+p,'4.5811')
            test('Credit, fourth test, one step',D('1.059')+u+t/2+route(t,y,e)-ln(y)+p,'4.58')
            z,e=D('.0128'),D('.32')
            h=e*(y-z);r=(1-y)/4-D('.00015')
            assert 0<z<y/2 and 2*z+h<minimum(u,r) and h<D('.10') and 9*z+4*h<1
            assert y*D('1.0001')<minimum(4*r,6*(r-h)) and 2*z+2*h+D('1.501')*y<1
            test('Credit, fourth test, longer leaf',s+u/2+z/2+guide[e]*(y-z)-ln(y)+p,'4.5810')
            s=D('1.065')
        assert y<2*b-1-D('.00000004') and y<=D('.28')
        test('Tiny '+fmt(b,5),s+q*y-ln(y)+p,'4.5816')
        test('Credit '+fmt(a,5),2*b+D('1.5')*a-ln(a)+p,'4.5816')
        s0=2*b+a
    U=D('1.11')
    assert s0==U and D(".0526")+D(".0574")==D(".11")
    for g,cap in [(D('.55'),'4.5818'),(U,'5.21')]:
        test('Long period',1+g+via(D('.555'),D('.1099'))+p,cap)
        test('Intermediate period',maximum(U,g+D('.555'))+via(D('.5303'),D('.0605'))+p,cap)
        vals=[]
        for i in range(5110,5303):
            w=D(i+1)/10000
            y=2*D(i)/10000-1-D('.0001')
            u=y+D('.0021')
            vals.append(maximum(2*w+D('.0526'),g+D('.54'))+q*(y+D('.0002'))+ln(u/y)+E[u])
        test('Climb before accelerated trace',maximum(*vals)+p,cap)
    y=D('.0219');u=D('.024')
    test('Conditional noninvolution',D('1.092')+q*y+ln(u/y)+E[u]+p,'4.5818')
    test('Initial bound',D('.022')+D('.0526')+q*D('.022'),'.17')
    assert D('2')*D('.511')-1+D('.002')<X
    assert Cshort<D('1.464875') and C<D('2.419875')
    y=D('.1399');via(BETA,y)
    t=D(0)
    vals=[]
    for s in ['0 .021 0','.021 .036 .032 .226 .1399']:
        lo,hi,v,*rs=map(D,s.split())
        assert t==lo and hi>lo
        t=hi;P=D(0)
        if lo>0:
            assert lo>=D('.001') and ln(v/lo)<1-BETA
            for e,u in zip(rs[::2],rs[1::2]):
                P+=route(v,u,e)
                v=u
            assert v==y
        else:P=q*y
        vals.append(1-BETA+P+E[y]-D('4.35')*(X-hi))
    assert t==X and maximum(*vals)<E[X]
    test('Fixed exit after credit',maximum(*vals),'2.610717')
    test('Short order criterion',Cshort+E[X]+p,'4.581582')
    test('General diameter',C+E[X]+p,'5.540')
    assert U+D('.54')<=D('1.65') and 2*D('.5345')-1+D('.002')<D('.0711')
    v=D('.0288');a=D('.0179')
    assert a<v and q*a+ln(v/a)<D('.5345')
    vals=[]
    for i in range(5345,5600):
        lo,hi=D(i)/10000,D(i+1)/10000
        y=2*lo-1-D('.0001')
        H=y+D('.0002')
        e=D('.32') if i<5400 else D('.21')
        assert lo+q*y>D('.561') and lo+route(v,y,e)>D('.561')
        mark=y+D('.0021')
        vals.append(hi+maximum(D('1.036')+q*H,U+route(v,H,e))+ln(mark/y)+E[mark]+p)
    test('Auxiliary intermediate powers',maximum(*vals),'4.58')
    aux=[]
    for a in (D('.56'),D('.568')):
        y=2*a-1-D('.0001')
        aux.append(a+maximum(D('1.036')+q*y,U+route(v,y,D('.21')))-ln(y)+p)
    for a in (D('.568'),D('.64005'),D('.92')):
        y=minimum(D('.28'),2*a-1-D('.0001'))
        aux.append(U+a+via(a,y)+p)
    test('Auxiliary power',maximum(*aux),'4.58')
    assert q*D('.0244')+ln(D('.057')/D('.0244'))<D('.92')
    test('Long period below .985',D('.985')+maximum(D('1.049')+q*D('.28'),
         U+route(D('.057'),D('.28'),D('.202')))-ln(D('.28'))+p,'4.58')
    a=D('.0209');v=D('.0526')
    assert 2*(a+D('.00001'))<=D('.042') and a<v and q*a+ln(v/a)<D('.985')
    test('Auxiliary long period, first two ranges',D(1)+maximum(D('1.042')+q*D('.28'),
         D('1.0455')+route(v,D('.28'),D('.187')))-ln(D('.28'))+p,'4.5810')
    a=D('.0227');v=D('.057')
    assert 2*(a+D('.00001'))<=D('.0455') and a<v and q*a+ln(v/a)<D('.985')
    test('Auxiliary long period, last range',D(1)+U+route(v,D('.28'),D('.202'))-ln(D('.28'))+p,'4.58')
    for y,cap in [[".024","2.826074"],[".036","2.616707"],[".0711","2.255386"],[".1","2.072840"],[".1099","2.018025"],[".1179","1.976355"],[".1319","1.908199"],[".1399","1.863412"],[".1559","1.801690"],[".1684","1.749655"],[".1808","1.699610"],[".1883","1.669720"]]:
        test('Trace '+y,E[D(y)],cap)
    test('Trace .1948',E[TOP],'1.635782')
    return E
if __name__=='__main__':check()

"""Integer and rational audit of the order-statistic permanent certificate. Python 3.10+."""
from pathlib import Path
from math import comb
from functools import lru_cache
import json,sys
if not __debug__: raise RuntimeError('Assertions must be enabled')
H=10**18  # fee and cap units
N=86
def up(a,b):return -(-a//b)
R=2**152
@lru_cache(None)
def log(a,b):
    """Upper bound H log2(a/b), by monotone repeated squaring."""
    assert min(a,b)>0
    e=a.bit_length()-b.bit_length()
    a<<=max(0,-e);b<<=max(0,e)
    if a<b:a*=2;e-=1
    assert b<=a<2*b
    m=up(a*R,b)
    for _ in range(72):
        e*=2;m*=m
        if m>=2*R*R:e+=1;m=up(m,2*R)
        else:m=up(m,R)
        assert R<=m<=2*R
    return up(H*(e+1),1<<72)
import lzma
R0=10**21
B0=1<<30
def integer(x):
    return type(x)==int or type(x)==list and all(map(integer,x))
def prices(o):
    a,b,z,y=o
    assert min(o)>0 and z*y<=R0*R0
    return [log(x,y) for x,y in ((R0+a,R0),(R0,b),(R0+b,R0),(R0,a),(a,R0),(b,R0),(R0+z,R0),(R0+y,R0),(R0*R0,z*y))]
@lru_cache(None)
def errs(a,k,t):
    # Condition on the position of one row
    r=B0-t
    x=sum(comb(a-1,j)*t**j*r**(a-1-j) for j in range(k-1))
    y=sum(comb(a-1,j)*t**j*r**(a-1-j) for j in range(k,a))
    return (t*x,r*y,B0**a)
def fees(keys,t,h,o):
    A,R,B,L,LL,RR,U,V,W=prices(o)
    common=t*A+(B0-t)*B+B0*V
    out=[]
    for a,k in enumerate(keys,1):
        x,y,b=errs(a,k,t)
        cur=(a-1)*max(0,(k*L+(a-k)*RR) if k>=2 else 0,((a-k+1)*R+(k-1)*LL) if k<a else 0)
        out.append(up(common,B0)+up(x*L+y*R,b)+up(cur*h*h,8*B0**2))
    for a in range(len(keys)+1,87):
        out.append(up((common+min(t,B0-t)*U)*a+B0*W,B0*a))
    return out
def simple(c,o):
    A,_,_,L,_,_,U,V,W=prices(o)
    assert 1<=c<=85 and o[0]<=R0
    return [A+V+(up(L*(2**(a-1)-comb(a-1,(a-1)//2)),2**a) if a<=c else up(U*a+2*W,2*a))for a in range(1,87)]
def lin(C,links):
    v=[0]*86
    for j,z in links:
        assert 0<=j<len(C) and z>=0
        v=[x+z*y for x,y in zip(v,C[j])]
    return v
def pricesM(data,c):
    weights,ratio=data
    g=10**24
    assert 2<=len(weights)<=86 and weights[0]==g and 0<ratio<g
    assert all(a>=b>0 for a,b in zip(weights,weights[1:]))
    base=[up(log(g,m),H//10**15)for m in weights];base[0]=0
    tail=up(log(g,ratio),H//10**15)
    n=len(base)-1
    def val(i):return base[min(n,i)]+max(0,i-n)*tail
    assert min(base)>=0 and all(val(i)<=val(i+1)and val(i)>=tail*i for i in range(n+1))
    assert all(val(i+j)<=val(i)+val(j) for i in range(1,n+1)for j in range(i,n+1))
    f=log(sum(weights[:-1])*(g-ratio)+g*weights[-1],g*(g-ratio))
    z=[up(max(val(j)+val(a-j)for j in range(a+1))*(H//10**15),2*a)for a in range(1,max(86,2*n)+1)]
    return [f]*c+[f+b for b in z[c:85]]+[f+max(z[85:]+[up(tail*(H//10**15),2)])]
from fractions import Fraction
@lru_cache(120000)
def marks(n,k,t,d):
    # Weighted by one tagged early, late or off-side row.
    u=d-t
    L=n*t*sum(comb(n-1,i)*t**i*u**(n-1-i)for i in range(k-1))
    R=n*u*sum(comb(n-1,i)*t**i*u**(n-1-i)for i in range(k,n))
    P=sum(comb(n,i)*t**i*u**(n-i)for i in range(k,n+1))
    return L,R,P,d**n
def fresh(plan,side,x,dx,o):
    c,h,r,f,g,ka=plan
    assert 1<=c<=85 and 1<h<=c+1 and 2*(h-1)<c+1
    assert 0<r<1000 and 0<=f<=1000 and 0<g<=1000 and 0<ka<=1000
    if side:r=1000-r
    u,v,w,z,b=o;Q=R0
    assert 0<min(o) and max(o)<=Q and z<Q
    X,Y,W,V,B=[log(Q,i)for i in o]
    a0,a1=log(u,Q),log(v,Q)
    Z=Fraction(z,Q);G=Fraction(b,Q)
    P=1+Fraction(w,Q)*(sum(Z**i*G**(h-i) for i in range(1,h))+Z**h/(1-Z))
    d=B0*1000
    const=log(P.numerator,P.denominator)+up(x*r*log(Q+u,Q)+(d-x*r)*log(Q+v,Q),d)
    def fee(a,n,k,t,l,den):
        A,C,D,m=marks(n,k,t,den)
        y=up(A*X+(C+(a-n)*D)*Y,m)
        K=n*(n-1)*max(0,k*X+(a-k)*a1 if k>=2 else 0,(a-k+1)*Y+(k-1)*a0 if k<n else 0)
        return y+up(K*l*l,8*den**2)
    out=[]
    for a in range(1,c+1):
        k=(a*g+999)//1000
        if side:k=a+1-k
        out.append(const+up(fee(a,a,k,x*r,dx*r,d),a))
    S=x*V+(B0-x)*B
    for a in range(c+1,87):
        extra=0
        if a<86:
            for j in range(1,h):
                n=a-j;k=min(n,(a*ka+999)//1000)
                y=fee(a,n,k,x,dx,B0)
                extra=max(extra,f*((y-W)*B0-S*n),f*(x*j*X-W*B0-S*j)+(1000-f)*B0*B*(h-j))
        else:extra=1000*B0*B*(h-1)
        out.append(const+up(W*d+S*r*a+extra,d*a))
    return out
def pcheck(plan,cuts,rows,norm,cap,C,D):
    assert len(cuts)==2 and len(cap)==86 and norm>0
    ct=od=0;sl=10**120
    for i,T0 in enumerate(cuts):
        assert T0[0]==0 and T0[-1]==B0
        for l,r in zip(T0,T0[1:]):
            assert l<r and rows[ct][1]==rows[ct+1][1]
            for t in (l,r):
                links,mix=rows[ct];ct+=1
                v=lin(C,links)
                for weight,o in mix:
                    assert weight>=0;od+=1
                    F=fresh(plan,i,t,r-l,o)
                    v=[x+weight*(y-D)for x,y in zip(v,F)]
                slack=min(x*H-y for x,y in zip(cap,v))
                assert slack>=0,(i,t,slack)
                sl=min(sl,slack)
    assert ct==len(rows)
    C.append([up(x*H,norm)for x in cap])
    return ct,od,sl

# Exact support test for a representative ordinary subset and its cover.
def packprice(spec):
    K=10**12
    if len(spec)==2:
        a,b=spec
        assert 0<a<=K//2 and 0<b<K
        u,q=Fraction(a,K),Fraction(b,K)
        m=(1-u)/2
        if q<u:m=min(m,u*q/(u-q))
        r=min(q,m/(1+m))
        z=r/(m-r);w=r/(1-r)
        assert 0<z*w<=1
        def product(f,x):
            assert f>=0
            return up(f.numerator*log(x.numerator,x.denominator),f.denominator)
        return (product(u,1/u)+product(1-u,1/(1-u))
                +product(u,u/(u+m))+product(m,m/(u+m))
                +product(m,1+z)+product(q,1/(z*w))+log((1+w).numerator,(1+w).denominator))
    if len(spec)==4:
        A,Q,Y,T=spec
        return seriesprice(A,Q,[A],[Y],[Fraction(Y*T,K*K)])
    A,Q,X,Y,T=spec
    return seriesprice(A,Q,X,Y,[Fraction(t,K) for t in T])
def seriesprice(A,Q,X,Y,T):
    K=10**12
    assert 0<A<=K//2 and Q>0 and sum(X)==A and sum(Y)<K-A
    assert len(X)==len(Y)==len(T)>0 and min(X+Y)>0 and min(T)>0
    def aux(m,t):
        b=min(Fraction(Q,K),t/(1+t))
        z=b/(t-b);w=b/(1-b)
        assert z*w<=1
        def ln(q):return log(q.numerator,q.denominator)
        return ln(1+w)+up(Q*ln(1/(z*w))+m*ln(1+z),K)
    h=up(A*log(K,A)+(K-A)*log(K,K-A),K)
    mx=h;m=0
    for x,y,t in zip(X,Y,T):
        mx=max(mx,h+aux(m,t))
        h+=up(x*log(x,x+y)+y*log(y,x+y),K)
        m+=y
        mx=max(mx,h+aux(m,t))
    return max(mx,h+aux(K-A-m,Fraction(K-A-m,K)))
def acct(spec,rs,norm,cap,C,D):
    rate=packprice(spec)
    assert rate<D and len(rs)==86 and len(cap)==86 and norm>0
    A,Q=spec[:2];K=10**12;sl=10**120
    for a,(links,coef) in enumerate(rs,1):
        assert coef>=0
        v=lin(C,links)
        for i in range(1,87):
            if a<86:
                q=max(a,i)
                b=up(H*(K*a-A*q-Q*q*a),K*q*a)
            else:b=up(H*(A-K*int(i<86)),K)
            sl=min(sl,H*cap[i-1]-v[i-1]-coef*b)
        assert sl>=0
    C.append([up(x*H,norm)for x in cap])
    return sl

def check(path):
    d,plan,w=json.loads(lzma.decompress(path.read_bytes()))
    assert type(d)==int and d>0 and integer(w)
    print('target per billion',d,'bytes',path.stat().st_size,flush=True)
    D=d*(H//10**9)
    C=[];ct=0;od=0;sl=10**100;counts=[0,0,0,0,0]
    for j,(tag,*args) in enumerate(plan):
        assert integer(args)
        counts['HRMPA'.index(tag)]+=1
        if tag=='A':
            sl=min(sl,acct(*args,C,D));continue
        if tag=='P':
            n1,n2,s0=pcheck(*args,C,D);ct+=n1;od+=n2;sl=min(sl,s0);continue
        if tag in ('R','M'):
            keys,t,rows,norm,cap,*opt=args
            assert len(opt)==int(tag=='M')
            if opt:cost=pricesM(opt[0],len(keys))
            assert 1<=len(keys)<=85 and all(1<=k<=a for a,k in enumerate(keys,1))
            assert t[0]==0 and t[-1]==B0 and B0//2 in t and all(a<b for a,b in zip(t,t[1:]))
            assert len(rows)==2*(len(t)-1) and norm>0 and len(cap)==86
            for i,(links,mix) in enumerate(rows):
                assert mix==rows[i^1][1], "prices differ across interval"
                v=lin(C,links);ct+=1
                for weight,o in mix:
                    assert weight>=0;od+=1
                    f=fees(keys,t[(i+1)//2],t[i//2+1]-t[i//2],o)
                    if opt:
                        x=t[(i+1)//2]
                        l,r=o[:2]
                        v0=up(x*log(R0+l,R0)+(B0-x)*log(R0+r,R0),B0)
                        f=[(f[i]-log(R0+o[3],R0) if i<len(keys) else v0)+b for i,b in enumerate(cost)]
                    v=[x+weight*(y-D) for x,y in zip(v,f)]
                slack=min(a*H-b for a,b in zip(cap,v))
                assert slack>=0,(j,i,slack)
                sl=min(sl,slack)
            C.append([up(x*H,norm) for x in cap])
        else:
            assert tag=='H'
            f=simple(*args)
            v=[x-D for x in f]
            m=max(max(map(abs,v)),H//10**6)
            C.append([up(x*H,m) for x in v])
    z=lin(C,w)
    print('counts H R M P A',counts,'branches',ct,'odds',od,'min slack',sl,'max final',max(z),'scale',H*R0,flush=True)
    assert max(z)<0
    print('PASS global',d)
    return d
if __name__=='__main__':
    for name in sys.argv[1:] or sorted(Path('.').glob('*.xz')):check(Path(name))

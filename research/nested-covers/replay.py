"""Second certificate replay using a different logarithm bound and tagged rows.
Python 3.10+. No code imports from verify.py.
"""
import json,sys
from pathlib import Path
from functools import lru_cache
from math import comb
from hashlib import sha256
if not __debug__:raise RuntimeError("Do not disable assertions")
H=10**21
B=10**29
def series(a,b):
    u,v=a-b,a+b
    assert 0<=3*u<=v
    ans=0; y,z=2*B*u,v
    for i in range(1,69,2):
        ans+=y//(z*i)
        y*=u*u;z*=v*v
    return ans
LN=series(2,1)
@lru_cache(None)
def log(a,b):
    assert min(a,b)>0
    e=0
    while a>=2*b:b*=2;e+=1
    while a<b:a*=2;e-=1
    return H*e+-(-(series(a,b)+35)*H//LN)
# This replay sums errors over all positions of a block, without conditioning.
import lzma
Q=10**21
T=2**30
def ceildiv(a,b):
    return (a+b-1)//b
def checkints(x):
    if type(x)==list:
        for t in x:checkints(t)
    else:assert type(x)==int
@lru_cache(None)
def block(a,k,t):
    m=T-t
    weights=[comb(a,j)*pow(t,j)*pow(m,a-j) for j in range(a+1)]
    assert sum(weights)==T**a
    l=sum(j*weights[j] for j in range(k))
    r=sum((a-j)*weights[j] for j in range(k,a+1))
    return l,r,a*T**a
def row(prices,rank,x,width,coarse=False):
    u,v,z,y=prices
    assert 0<z*y<=Q*Q and min(prices)>0
    c=len(rank)
    ans=[]
    A,B=log(Q,u),log(Q,v)
    J=log(Q+y,Q)*T+log(Q+u,Q)*x+log(Q+v,Q)*(T-x)
    M=log(Q+z,Q)*min(x,T-x)
    N=log(Q*Q,z*y)
    for a,k in enumerate(rank,1):
        if coarse:
            assert u<=Q
            error=sum(min(j,a-j)*comb(a,j) for j in range(a+1))
            ans.append(ceildiv(J,T)+ceildiv(A*error,a*2**a))
        else:
            l,r,b=block(a,k,x)
            # Bernstein second differences of j*A or (a-j)*B. Compute both jumps directly.
            bound=0
            for j in (k-1,k):
                if 0<j<a:
                    def w(i):return (i,0) if i<k else (0,a-i)
                    m,n=[2*b-a-c for a,b,c in zip(w(j-1),w(j),w(j+1))]
                    t1=m*(A if m>=0 else -log(u,Q))
                    t2=n*(B if n>=0 else -log(v,Q))
                    bound=max(bound,(a-1)*(t1+t2))
            ans.append(ceildiv(J,T)+ceildiv(A*l+B*r,b)+ceildiv(width*width*bound,8*T*T))
    return ans+[ceildiv(J+M,T)+ceildiv(N,i)for i in range(c+1,87)]
def combine(edges,bank):
    accum=[0]*86
    for j,b in edges:
        assert 0<=j<len(bank) and b>=0
        for k,x in enumerate(bank[j]):accum[k]+=b*x
    return accum
def moving(k,w):
    from fractions import Fraction as F
    arr,r=w
    h=10**24;N=len(arr)-1
    assert arr[0]==h and 1<=N<=85 and 0<r<h
    Z=sum(F(x,h)for x in arr[:N])+F(arr[N],h-r)
    offset=log(Z.numerator,Z.denominator)
    assert all(arr[i]>=arr[i+1]>0 for i in range(N))
    def rounded(x):return F(ceildiv(log(h,x)*10**15,H),10**15)
    delta=rounded(r)
    cost=[F(0)]+list(map(rounded,arr[1:]))+[rounded(arr[-1])+j*delta for j in range(1,171-N)]
    assert all(cost[j]>=j*delta and cost[j+1]>=cost[j] for j in range(N+1))
    price=[F(0)]*171
    for i in range(171):
        for j in range(171-i):
            s=cost[i]+cost[j]
            if i<=N and j<=N:assert s>=cost[i+j]
            price[i+j]=max(price[i+j],s)
    q=[price[a]/(2*a)for a in range(1,171)]
    return [offset+ceildiv(r.numerator*H,r.denominator) for r in [F(0)]*len(k)+q[len(k):85]+[max([delta/2]+q[85:])]]
# Independent whole-block evaluation, split fee written as explicit mixtures.
from math import gcd
@lru_cache(90000)
def direct(m,k,num,den):
    u=den-num
    A=B=C=0
    for i in range(m+1):
        term=comb(m,i)*num**i*u**(m-i)
        if i<k:A+=i*term
        else:
            B+=(m-i)*term
            C+=term
    return A,B,C,den**m
def kernel(spec,flip,l,r,t,od):
    a0,h,cut,num,g,kappa=spec
    assert 1<=a0<86 and 2<=h and 2*(h-1)<=a0 and 0<min(g,kappa)<=max(g,kappa)<=1000
    assert cut in range(1,1000) and num in range(1001)
    m=1000-cut if flip else cut
    assert min(od)>0 and max(od)<=Q
    x,y,b,u,v=od
    assert u<Q
    # Common denominator for sum_{i>=1} w z^i beta^(h-i)_+
    den=Q**(h+1)*(Q-u)
    top=den+b*((Q-u)*sum(u**k*v**(h-k) for k in range(1,h))+Q*u**h)
    L,R,W,U,V=[log(Q,x0)for x0 in od]
    K=log(top,den)+ceildiv(t*m*log(Q+x,Q)+(1000*T-t*m)*log(Q+y,Q),1000*T)
    def err(a,j,k,M):
        n=a-j
        z=t*M;d=T*1000;g0=gcd(z,d)
        holes,late,fired,tot=direct(n,k,z//g0,d//g0)
        def wt(i):
            return (i,0) if i<k else (0,a-i)
        cur=0
        for i in [k-1,k]:
            if 0<i<n:
                e,f=[2*mid-low-high for low,mid,high in zip(wt(i-1),wt(i),wt(i+1))]
                cur=max(cur,e*(L if e>=0 else -log(x,Q))+f*(R if f>=0 else -log(y,Q)))
        return ceildiv(holes*L+(late+j*fired)*R,tot)+ceildiv(n*(n-1)*cur*((r-l)*M)**2,8*d*d)
    ans=[]
    for a in range(1,a0+1):
        rank=ceildiv(g*a,1000)
        ans.append(K+ceildiv(err(a,0,a+1-rank if flip else rank,m),a))
    price=t*U+(T-t)*V
    for a in range(a0+1,87):
        unit=1000*T
        val=W*unit+a*price*m
        bound=val
        if a==86:bound+=(h-1)*V*unit
        else:
            for j in range(1,h):
                for size,mask in [(j,j*t*L),(a-j,T*err(a,j,min(a-j,ceildiv(kappa*a,1000)),1000))]:
                    whole=mask*1000+(a*m-1000*size)*price
                    hidden=val+unit*V*max(0,h-size)
                    bound=max(bound,ceildiv(num*whole+(1000-num)*hidden,1000))
        ans.append(K+ceildiv(bound,a*unit))
    return ans
def promote(rec,bank,target):
    spec,cuts,rows,scale,vec=rec
    assert len(cuts)==2 and scale>0 and len(vec)==86
    endpoints=tests=0;gap=10**100
    for flip,grid in enumerate(cuts):
        assert grid==sorted(set(grid)) and grid[0]==0 and grid[-1]==T
        for l,r in zip(grid,grid[1:]):
            for t in [l,r]:
                links,od=rows[endpoints];endpoints+=1
                if t==l:prev=od
                else:assert prev==od
                v=combine(links,bank)
                for factor,rate in od:
                    assert factor>=0
                    tests+=1
                    f=kernel(spec,flip,l,r,t,rate)
                    for j in range(86):v[j]+=factor*(f[j]-target)
                assert all(y<=H*x for x,y in zip(vec,v))
                gap=min(gap,min(H*x-y for x,y in zip(vec,v)))
    assert endpoints==len(rows)
    bank.append([ceildiv(z*H,scale)for z in vec])
    return endpoints,tests,gap

def packed(spec):
    from fractions import Fraction as F
    def read(xs):return [F(v,10**12)for v in xs]
    u,q=read(spec[:2])
    if len(spec)==2:
        assert 0<u<=F(1,2) and 0<q<1
        # Test the ends and both possible internal exceptional points.
        def xl(x):
            if x==0:return 0
            return ceildiv(x.numerator*log(x.numerator,x.denominator),x.denominator)
        end=(1-u)/2
        cand=[F(0),end,min(end,q/(1-q))]
        if u>q:cand.append(min(end,q*u/(u-q)))
        def neg(x):return 0 if not x else ceildiv(x.numerator*log(x.denominator,x.numerator),x.denominator)
        # H(u) - E(u,m) + H(b) + E(b,m-b)
        def evaluate(m):
            b=min(q,m/(1+m))
            return neg(1-u)+neg(u+m)+2*xl(m)+2*neg(b)+neg(1-b)+neg(m-b)
        return max(map(evaluate,cand))
    if len(spec)==4:
        y,t=read(spec[2:]);A=[u];Y=[y];T=[t*y]
    else:
        A,Y,T=map(read,spec[2:])
    assert 0<u<=F(1,2) and q>0 and sum(A)==u and 0<sum(Y)<1-u
    assert len(A)==len(Y)==len(T) and min(A+Y+T)>0
    def times(v,w):
        if v<0:v=-v;w=1/w
        return ceildiv(v.numerator*log(w.numerator,w.denominator),v.denominator)
    def bits(x,y):return times(x,(x+y)/x)+times(y,(x+y)/y)
    Hu=bits(u,1-u)

    # evaluate the tangent by its value and derivative at a positive reference mass
    def bound(x,ref):
        b=min(q,ref/(1+ref))
        return bits(b,1-b)+bits(b,ref-b)+times(x-ref,ref/(ref-b))
    scores=[Hu]
    cost=Hu
    for i,ref in enumerate(T):
        for j in [i,i+1]:
            mask=Hu+sum(times(x,x/(x+y))+times(y,y/(x+y)) for x,y in zip(A[:j],Y[:j]))
            scores.append(mask+bound(sum(Y[:j]),ref))
    r=1-u-sum(Y)
    return max(*scores,mask+bound(r,r))
def packrow(args,ineq,D):
    from fractions import Fraction as F
    spec,branches,scale,vec=args
    assert packed(spec)<D and scale>0 and len(vec)==len(branches)==86
    u,q=[F(v,10**12) for v in spec[:2]]
    gap=10**100
    for j,(links,b) in enumerate(branches):
        assert b>=0
        base=combine(links,ineq)
        if j==85:A=[u-1]*85+[u]
        else:A=[F(1,max(i,j+1))-u/(j+1)-q for i in range(1,87)]
        for x,y,z in zip(A,base,vec):
            gap=min(gap,z*H-y-b*ceildiv(H*x.numerator,x.denominator))
        assert gap>=0
    ineq.append([ceildiv(x*H,scale) for x in vec])
    return gap

def run(fn):
    raw=lzma.open(fn).read()
    d,ls,weights=json.loads(raw)
    print('replay',d,sha256(raw).hexdigest(),flush=True)
    checkints([d,weights]);assert d>0
    target=d*(H//10**9);ineq=[];branches=0;tests=0;gap=10**100
    for i,(kind,*rest) in enumerate(ls):
        checkints(rest)
        if kind=='A':
            gap=min(gap,packrow(rest,ineq,target));continue
        if kind=='P':
            n1,n2,s0=promote(rest,ineq,target);branches+=n1;tests+=n2;gap=min(gap,s0);continue
        if kind in ('R','M'):
            k,cuts,rules,scale,vec,*extra=rest
            assert len(extra)==int(kind=="M")
            if extra:mv=moving(k,extra[0])
            assert len(vec)==86 and 0<len(k)<86 and scale>0
            assert all(1<=b<=a for a,b in enumerate(k,1))
            assert cuts[0]==0 and cuts[-1]==T and len(rules)==2*(len(cuts)-1)
            it=iter(rules)
            for left,right in zip(cuts,cuts[1:]):
                assert left<right and not left<T//2<right
                for pos in (left,right):
                    prev,fees=next(it)
                    if pos==left:shared=fees
                    else:assert shared==fees
                    v=combine(prev,ineq);branches+=1
                    for b,odds in fees:
                        assert b>=0;tests+=1
                        f=row(odds,k,pos,right-left)
                        if extra:
                            x,y,z,w=odds
                            J=ceildiv(log(Q+x,Q)*pos+log(Q+y,Q)*(T-pos),T)
                            f=[mv[j]+(f[j]-log(Q+w,Q) if j<len(k)else J) for j in range(86)]
                        for a in range(86):v[a]+=b*(f[a]-target)
                    margin=min(b*H-a for a,b in zip(v,vec))
                    assert margin>=0,(i,pos,margin)
                    gap=min(gap,margin)
            ineq.append([ceildiv(z*H,scale)for z in vec])
        else:
            assert kind=='H'
            c,odds=rest
            assert 1<=c<=85
            fee=row([odds[0],odds[0],*odds[2:]],[1]*c,T//2,0,True)
            v=[f-target for f in fee]
            div=max([abs(y) for y in v]+[H//1000000])
            ineq.append([ceildiv(f*H,div) for f in v])
    final=combine(weights,ineq)
    print(len(ineq),'rows',branches,'branches',tests,'prices. slack',gap,'largest final coordinate',max(final),'scale',H*Q,flush=True)
    assert max(final)<0
    print('PASS global replay',d,flush=True)
    return d
if __name__=='__main__':
    for f in sys.argv[1:] or sorted(Path('.').glob('*.xz')):run(f)

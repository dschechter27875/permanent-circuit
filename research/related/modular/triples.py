"""Exact small examples of three tables, profile extraction and padding."""
from itertools import combinations, permutations, product
from math import factorial,prod,comb
from random import Random
from collections import defaultdict, Counter
from functools import lru_cache
if not __debug__:raise RuntimeError("Enable assertions")
def parts(n):
    if not n:
        yield ()
        return
    for L in parts(n-1):
        yield L+((n-1,),)
        for j,B in enumerate(L):yield L[:j]+(B+(n-1,),)+L[j+1:]
def sign(a):return (-1)**(a-1)*factorial(a-1)
def unit(v,i):
    return v[:i]+(v[i]+1,)+v[i+1:]
def dec(v,i):
    return v[:i]+(v[i]-1,)+v[i+1:]
def mask(B):return sum(1<<i for i in B)
def check(A,k,rng,m,stat):
    n=len(A);full=(1<<n)-1;zero=(0,)*n
    def red(x):return x%m if m else x
    def block(B):
        return sign(len(B))*sum(prod(A[i][j] for i in B)for j in range(n))
    known=Counter()
    for pi in parts(n):
        hist=tuple(sum(len(B)==a for B in pi) for a in range(1,n+1))
        known[hist]+=prod(block(B)for B in pi)
    color=[rng.randrange(3)for _ in A]
    weights=[rng.choice((3,4))for _ in A]
    bins=[mask(i for i,x in enumerate(color) if x==g)for g in range(3)]
    deck=[[] for _ in range(3)]
    def owner(B):
        val=[sum(weights[i]for i in B if color[i]==g)for g in range(3)]
        best=[g for g,t in enumerate(val) if t==max(val)]
        return rng.choice(best) if rng.randrange(6) else rng.randrange(3)
    for i in range(n):deck[owner([i])].append((1<<i,0,0,i))
    for a in range(1,k+1):
        for B in combinations(range(n),a):deck[owner(B)].append((mask(B),a,block(B),-1))
    @lru_cache(None)
    def moment(x,b):
        if sum(a*t for a,t in enumerate(b,1))!=sum(x):return 0
        if not any(x):return 1
        j=next(i for i,t in enumerate(x)if t)
        t=x[j];z=0
        for a in range(k+1,t+1):
            if b[a-1]:
                y=x[:j]+(t-a,)+x[j+1:]
                z+=comb(t-1,a-1)*sign(a)*moment(y,dec(b,a-1))
        return red(z)
    @lru_cache(None)
    def table(c,small,d,q):
        F={(0,(0,)*k,zero):1}
        for bit,a,w,i in deck[c]:
            G=defaultdict(int,F)
            for (s,g,x),v in F.items():
                if s&bit:continue
                if a:
                    if g[a-1]<small[a-1]:G[s|bit,unit(g,a-1),x]+=v*w
                elif sum(x)<d:
                    for j in range(n):
                        y=unit(x,j)
                        if sum(t!=0 for t in y)<=q:G[s|bit,g,y]+=v*A[i][j]
            F={z:red(v)for z,v in G.items()if red(v)}
        out=defaultdict(list)
        for (s,g,x),v in F.items():out[s].append((g,x,v))
        return out
    @lru_cache(None)
    def padding(S):
        Q=[[(s&b).bit_count() for s in S]for b in bins]
        r=max(1,max((Q[i][j]+(5 if i==j else 3)-1)//(5 if i==j else 3)for i in range(3)for j in range(3)))
        pad=[0]*3;offset=n
        for i in range(3):
            row=0
            for j in range(3):
                size=(5 if i==j else 3)*r-Q[i][j]
                bits=((1<<size)-1)<<offset;offset+=size
                pad[j]|=bits;row|=bits
            assert [((S[j]|pad[j])&(bins[i]|row)).bit_count()for j in range(3)]==[r*(5 if i==j else 3) for j in range(3)]
        assert offset==33*r and sum(a|b for a,b in zip(S,pad))==2**offset-1
        return True
    tot=0
    for hist,reference in known.items():
        small=hist[:k];big=(0,)*k+hist[k:]
        d=sum((a+1)*v for a,v in enumerate(big));q=sum(big)
        X,Y,Z=(table(c,small,d,q)for c in range(3))
        ans=0
        for s,F in X.items():
          for t,G in Y.items():
            if s&t:continue
            u=full^s^t
            H=Z.get(u)
            if not H:continue
            assert padding((s,t,u))
            for (a,x,v),(b,y,w),(c,z,f) in product(F,G,H):
                if any(i+j+l!=r for i,j,l,r in zip(a,b,c,small)):continue
                M=moment(tuple(i+j+l for i,j,l in zip(x,y,z)),big)
                ans+=v*w*f*M
                stat['joins']+=1
        assert red(ans)==red(reference)
        stat['profiles']+=1;tot+=ans
    brute=sum(prod(A[i][j]for i,j in enumerate(T))for T in permutations(range(n)))
    assert red(brute)==red(tot)
    stat['paddings']+=padding.cache_info().currsize;stat['matrices']+=1
if __name__=='__main__':
 r=Random(280114);stat=Counter()
 for n in range(1,8):
    for k in sorted(set([min(n,2),min(n,3),n])):
        for m in [0,2,4,6]:
            check([[r.randint(-4,5)for _ in range(n)]for _ in range(n)],k,r,m,stat)
    print('PASS through n',n,dict(stat),flush=True)

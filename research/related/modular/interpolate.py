"""Low-support interpolation on a lower set, including rings with zero divisors.
Use a finite polynomial extension with differences of grid values invertible.
All computations below are exact. No third party libraries are required.
"""
from itertools import combinations, permutations
from math import comb, prod
from random import Random
from functools import lru_cache
from collections import Counter
from triples import parts,sign
if not __debug__:raise RuntimeError("Assertions required")
# For tests n<=7 choose Phi_(11*13), degree 120. The finite extension
# in the note makes all differences have polynomial inverses.
P,Q=11,13
N=P*Q;D=(P-1)*(Q-1)
phi=[]
for i in range(D+1):
    phi.append((i==0)-(i==1)+(phi[i-P] if i>=P else 0)+(phi[i-Q] if i>=Q else 0)-
               (phi[i-P-Q] if i>=P+Q else 0))
assert sum(phi)==phi[-1]==1
def canonical(x,mod):
    y=list(x)+[0]*max(0,D-len(x))
    for i in range(len(y)-1,D-1,-1):
        if y[i]:
            for j,c in enumerate(phi):y[i-D+j]-=c*y[i]
    return tuple(v%mod if mod else v for v in y[:D])
@lru_cache(None)
def mono(k):
    return canonical([0]*(k%N)+[1],0)
z=(0,)*D;one=mono(0)
def plus(a,b,m):
    return tuple((i+j)%m if m else i+j for i,j in zip(a,b))
def times(a,b,m):
    x=[0]*(2*D-1)
    for i,u in enumerate(a):
        if u:
            for j,v in enumerate(b):
                if v:x[i+j]+=u*v
    return canonical(x,m)
def diff(a,b,m):
    return plus(a,tuple(-t for t in b),m)
def grid(i):
    return mono(i-1) if i else z
@lru_cache(None)
def inv(a,b):
    assert P>a>b>=0
    if not b:y=mono(1-a)
    else:
        # (u-1) * (-sum_{j>=1} phi_j * sum_{h<j} u^h) = 1 mod Phi(u)
        y=z
        for j,c in enumerate(phi):
            if c:
                for h in range(j):
                    y=plus(y,tuple(-c*v for v in mono((a-b)*h+1-b)),0)
    assert times(y,diff(grid(a),grid(b),0),0)==one
    return y
def nodes(n,d,q):
    if n==0:
        yield ()
        return
    for k in range(d+1 if q else 1):
        for u in nodes(n-1,d-k,q-(k!=0)):yield (k,)+u
def newton(F,n,d,m):
    for i in range(n):
        # divided differences along each initial segment, high indices first
        for k in range(1,d+1):
            for a in sorted(F,key=lambda a:-a[i]):
                t=a[i]
                if t<k:continue
                b=a[:i]+(t-1,)+a[i+1:]
                F[a]=times(diff(F[a],F[b],m),inv(t,t-k),m)
    return {a:v for a,v in F.items() if sum(a)==d}
def test(A,c,mod,counts):
    n=len(A)
    @lru_cache(None)
    def small(B):
        return sign(len(B))*sum(prod(A[i][j] for i in B)for j in range(n))
    def red(t):return t%mod if mod else t
    # Group by profile and by the set of uncovered vertices.
    # Test evaluation uses only ordinary blocks and monomers.
    ref=Counter()
    for pi in parts(n):
        H=tuple(sum(len(B)==i for B in pi)for i in range(1,n+1))
        ref[H]+=prod(small(B)for B in pi)
    @lru_cache(None)
    def covers(J,H):
        if sum(a*b for a,b in enumerate(H,1))!=len(J):return 0
        if not J:return 1
        ans=0
        for a,b in enumerate(H,1):
            if b:
                for L in combinations(J[1:],a-1):
                    B=J[:1]+L
                    ans+=small(B)*covers(tuple(i for i in J if i not in B),H[:a-1]+(b-1,)+H[a:])
        return red(ans)
    @lru_cache(None)
    def mom(x,H):
        if not any(x):return int(not any(H))
        j=next(i for i,t in enumerate(x) if t)
        v=0
        for a,b in enumerate(H,c+1):
            if b and a<=x[j]:
                v+=comb(x[j]-1,a-1)*sign(a)*mom(x[:j]+(x[j]-a,)+x[j+1:],H[:a-c-1]+(b-1,)+H[a-c:])
        return red(v)
    @lru_cache(None)
    def linear(i,u):
        v=z
        for j,t in enumerate(u):
            if t:v=plus(v,tuple(x*A[i][j] for x in grid(t)),mod)
        return v
    @lru_cache(None)
    def evalprod(U,u):
        if not U:return one
        return times(linear(U[0],u),evalprod(U[1:],u),mod)
    total=0
    for H,result in ref.items():
        d=sum(a*b for a,b in enumerate(H[c:],c+1));q=sum(H[c:])
        support=list(nodes(n,d,q))
        assert len(support)==sum(comb(n,j)*comb(d,j) for j in range(q+1))
        C=[(U,covers(tuple(i for i in range(n)if i not in U),H[:c]))for U in combinations(range(n),d)]
        V={}
        for u in support:
            y=z
            for U,w in C:
                if w:y=plus(y,tuple(t*w for t in evalprod(U,u)),mod)
            V[u]=y
        counts['nodes']+=len(V)
        T=newton(V,n,d,mod)
        assert all(v[1:]==z[1:] for v in T.values())
        # Compare every retained monomial against direct expansion.
        for a,v in T.items():
            h=0
            for U,w in C:
                @lru_cache(None)
                def expand(g):
                    if not any(g):return 1
                    i=U[sum(g)-1]
                    return sum(A[i][j]*expand(g[:j]+(t-1,)+g[j+1:])for j,t in enumerate(g)if t)
                h+=w*expand(a)
            assert v[0]==red(h)
        ans=sum(v[0]*mom(a,H[c:])for a,v in T.items())
        assert red(ans)==red(result)
        counts['coefficients']+=len(T);counts['profiles']+=1
        total+=ans
    assert red(total)==red(sum(prod(A[i][j] for i,j in enumerate(pi))for pi in permutations(range(n))))
    counts['matrices']+=1
if __name__=='__main__':
    for B,k,rhs in [(2048,18595,18753),(4096,18700,18786)]:
        # k * 2^(2H(1/B)) < rhs
        assert k**B * B**(2*B) < rhs**B * (B-1)**(2*(B-1))
        print('PASS strict base comparison',B-1,k,rhs)
    rng=Random(899);stats=Counter()
    for n in range(1,8):
        for c in sorted(set([1,min(2,n),min(n,4)])):
            for m in [0,2,4,6]:
                test([[rng.randint(-3,3)for j in range(n)]for i in range(n)],c,m,stats)
        print('PASS n through',n,dict(stats),flush=True)

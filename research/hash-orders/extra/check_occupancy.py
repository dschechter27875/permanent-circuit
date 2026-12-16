"""Weighted assignment identity in a truncated polynomial ring.
Compare with every function by enumeration. No external packages.
"""
from itertools import product,permutations
from math import comb,prod
from random import Random
if not __debug__:raise RuntimeError('Run without -O')
def parts(n):
    if not n:
        yield ()
        return
    for pi in parts(n-1):
        yield pi+((n-1,),)
        for i,b in enumerate(pi):
            yield pi[:i]+(b+(n-1,),)+pi[i+1:]
def check(A,F,mod):
    n=len(A)
    red=lambda x:x%mod if mod else x
    z=(0,)*(n+1)
    one=(1,)+(0,)*n
    def add(a,b,c=1):return tuple(red(x+c*y) for x,y in zip(a,b))
    def scale(a,c):return tuple(red(x*c) for x in a)
    def mul(a,b):return tuple(red(sum(a[i]*b[k-i] for i in range(k+1))) for k in range(n+1))
    P=one
    K=[]
    for f in F:
        unit=(1,f[0])+(0,)*(n-1)
        inv=tuple(red((-f[0])**i) for i in range(n+1))
        assert mul(unit,inv)==one
        P=mul(P,unit)
        g=[one]+[scale((0,)+inv[:-1],f[t]) for t in range(1,n+1)]
        w=[z]
        for t in range(1,n+1):
            y=g[t]
            for a in range(1,t):y=add(y,mul(w[a],g[t-a]),-comb(t-1,a-1))
            w.append(y)
        K.append(w)
    val=z
    for pi in parts(n):
        term=P
        for b in pi:
            v=z
            for j in range(n):v=add(v,K[j][len(b)],prod(A[i][j] for i in b))
            term=mul(term,v)
        val=add(val,term)
    oracle=0
    for h in product(range(n),repeat=n):
        oracle+=prod(A[i][h[i]] for i in range(n))*prod(F[j][h.count(j)] for j in range(n))
    assert val[n]==red(oracle),(n,mod,val[n],red(oracle))
    return val[n]
def match(A,l,r):
    def rec(i,S):
        if i==len(A):return prod(r[j] for j in S)
        return l[i]*rec(i+1,S)+sum(A[i][j]*rec(i+1,S-{j}) for j in S)
    return rec(0,set(range(len(A))))
if __name__=='__main__':
    rng=Random(417)
    def rand():return rng.randrange(-3,4)
    calls=0;fixed=0
    for n in range(1,7):
        for mod in (None,2,4,6,9):
            A=[[rand() for _ in range(n)] for _ in range(n)]
            F=[[rand() for _ in range(n+1)] for _ in range(n)]
            F[0][0]=0
            if n>1:F[1][0]=2
            check(A,F,mod)
            check(A,[[1]+[0 if t%2 else 1 for t in range(1,n+1)] for j in range(n)],mod)
            calls+=2
            if n>=2:
                B=[row[:-1] for row in A[:-1]]
                l=[row[-1] for row in A[:-1]];r=[rand() for _ in B]
                C=A[:-1]+[[0]*(n-1)+[1]]
                G=[[x,1]+[0]*(n-1) for x in r]+[[1]*(n+1)]
                v=check(C,G,mod);m=match(B,l,r)
                assert v==(m%mod if mod else m)
                calls+=1;fixed+=1
        print('PASS through n',n,'function comparisons',calls,'direct matching comparisons',fixed,flush=True)

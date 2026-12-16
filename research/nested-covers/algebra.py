"""Small exact controls for the written construction. No asymptotic claim depends on these examples."""
from functools import lru_cache
from itertools import combinations, product, permutations
from math import prod, factorial, comb
from collections import Counter
from random import Random
if not __debug__: raise RuntimeError('Assertions required')
@lru_cache(None)
def children(parent,k,b):
    todo=set(combinations(parent,k));out=[]
    while todo:
        c=max(combinations(parent,b),key=lambda x:sum(s in todo for s in combinations(x,k)))
        out.append(c);todo.difference_update(combinations(c,k))
    return tuple(out)
def path(n,U,l=4):
    p=tuple(range(n));k=len(U);sets=[]
    for j in range(l,-1,-1):
        p=next(c for c in children(p,k,k+(n-k)*j//(2*l)) if U.issubset(c))
        sets.append(frozenset(p))
    assert sets[-1]==U
    return tuple(reversed(sets))
def cover_test():
    total=0
    for n in range(1,11):
        for k in range(n//2+1):
            paths=[path(n,frozenset(U))for U in combinations(range(n),k)]
            total+=len(paths)
            for j in range(5):
                s=k+(n-k)*j//8
                suffix={p[j:] for p in paths}
                assert len(suffix)*comb(s,k)>=comb(n,k)
                assert all(len(p[0])==s for p in suffix)
            for a in paths:
                moves=[a[0]]+[y-x for x,y in zip(a,a[1:])]+[set(range(n))-a[-1]]
                assert sum(map(len,moves))==n and len(set().union(*moves))==n
    print('PASS nested covers, input masks',total)
def parts(rows):
    if not rows:
        yield ();return
    a,*r=rows
    for p in parts(r):
        yield ((a,),)+p
        for i,v in enumerate(p):
            yield p[:i]+((a,)+v,)+p[i+1:]
def mult(seq):
    c=Counter(seq)
    return tuple(c.get(i,0)for i in range(1,7))
def h(a):return (-1)**(a-1)*factorial(a-1)
@lru_cache(None)
def masks(n,k,c):
    for_key=[]
    for t in range(n//2+1):
        for s in combinations(range(n),t):
            for blocks in parts(s):
                if all(len(b)<=c for b in blocks) and sum(len(b)==c for b in blocks)==k:
                    for_key.append((frozenset(s),blocks))
    return for_key
def test(n,typ,c,k,mod):
    A=[[rng.randrange(-3,5)for j in range(n)]for i in range(n)]
    def av(i,j):return A[i][j]
    @lru_cache(None)
    def w(b):return h(len(b))*sum(prod(av(i,j)for i in b) for j in range(n))
    brute=sum(prod(w(b)for b in pi)for pi in parts(list(range(n))) if mult(map(len,pi))==typ)%mod
    # Select the ordinary blocks, then route by the canonical chain.
    ordinary=Counter()
    for U,bs in masks(n,k,c):
        if mult(map(len,bs))[:c-1]!=typ[:c-1]:continue
        for cols in product(range(n),repeat=len(bs)):
            key=max(((j,min(b))for b,j in zip(bs,cols)if len(b)==c),default=(-1,-1))
            ordinary[path(n,U),key]+=prod(h(len(b))*prod(av(i,j)for i in b)for b,j in zip(bs,cols))
    # Store the exceptional low load separately.
    L=Counter()
    z=(0,)*(n+1)
    for (p,key),v in ordinary.items():L[p,key,z]+=v
    def advance(d,rows,key):
        J,r=key
        for i in sorted(rows):
            t=Counter()
            for x,v in d.items():
                for j in range(n):
                    y=list(x);y[j]+=1;y[n]+=int(j==J and i<=r)
                    t[tuple(y)]+=v*av(i,j)
            d=t
        return d
    for level in range(4):
        out=Counter()
        for (p,key,x),v in L.items():
            for y,q in advance({x:v},p[1]-p[0],key).items():out[p[1:],key,y]+=q
        L=out
    @lru_cache(None)
    def moment(x,key):
        J,r=key
        need=list(typ);need[:c-1]=[0]*(c-1);need[c-1]-=k
        @lru_cache(None)
        def go(j,low,high,a):
            if not low+high:
                if j==n-1:return int(not any(a))
                m=x[n]if j+1==J else 0
                return go(j+1,m,x[j+1]-m,a)
            b=0
            for sz in range(c,low+high+1):
                if not a[sz-1]:continue
                u=list(a);u[sz-1]-=1
                for i in range(int(low>0),min(low,sz)+1):
                    if sz-i>high or (sz==c and (j<J or (j==J and i>0))):continue
                    ways=comb(low-1,i-1)*comb(high,sz-i)if low else comb(high-1,sz-1)
                    b+=h(sz)*ways*go(j,low-i,high-sz+i,tuple(u))
            return b
        t=x[n]if J==0 else 0
        return go(0,t,x[0]-t,tuple(need))
    @lru_cache(None)
    def right(s,key):return advance({z:1},set(range(n))-s,key)
    total=sum(v*q*moment(tuple(a+b for a,b in zip(x,y)),key)
         for ((s,),key,x),v in L.items()for y,q in right(s,key).items())%mod
    assert total==brute,(typ,c,k,mod,total,brute)
def controls():
    # Each index is a distinguished chunk. Count matches and column-composition classes.
    for d in (2,3,4):
        for m in range(1,5):
            perms=list(permutations(range(m)))
            assert sum(1 for _ in product(perms,repeat=d-1))==factorial(m)**(d-1)
    for classes in (2,4):
        for b in range(1,3):
            for l in range(6):
                total=sum(prod(comb(i+b-1,i)for i in x)for x in product(range(l+1),repeat=classes)if sum(x)==l)
                assert total==comb(classes*b+l-1,l)
    print('PASS factorial joins and column class counts')
rng=Random(82)
if __name__=='__main__':
    cover_test()
    for mod in (2,6,17,2**200):
        for t,c,k in [((1,1,1,1),1,1),((1,1,2),1,1),((2,2),2,1),((2,2,1),2,0),((1,1,3),1,1),((2,2,2),2,1),((1,2,2,1),1,1)]:
            test(sum(t),mult(t),c,k,mod)
    print('PASS 28 comparison runs including composite moduli, partial boundaries and protected moments')
    controls()

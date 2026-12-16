"""Independent integer interval verification, with full small-prime valuations.
Estimates use interval endpoints only. Floating point chooses a rational price.
"""
from functools import lru_cache
from collections import Counter
from math import prod, factorial
from itertools import permutations
from random import Random
from triples import parts
if not __debug__:raise RuntimeError('Enable assertions')
D=2**17
T=2**64
G=65536
@lru_cache(None)
def high(a,b):
    assert a>=b>0
    x,y=a**G,b**G
    k=max(0,x.bit_length()-y.bit_length())
    if y<<k<x:k+=1
    assert (y<<k)>=x
    return k
def sweep(p,s):
    # Factorials up to 2048, by recurrence with explicit divisions.
    # For a>2048: sum floor((a-1)/p^i) >= a sum p^-i - J.
    B=2048;j=1
    while p**(j+1)<=B:j+=1
    u=B*p**j;v=B*sum(p**k for k in range(j))-j*p**j
    assert v>0
    vals=[0,0];x=0
    for i in range(1,B):
        y=i
        while not y%p:
            x+=1;y//=p
        vals.append(x)
    keep=[]
    h,k=u,v
    for a in range(B,p,-1):
        if a*k>vals[a]*h:
            keep.append((a,vals[a]));h,k=a,vals[a]
    worst=0
    first=D*910680//10**6
    assert first*10**6<D*910680
    for i in range(first,D):
        # floor T*(i/D)^a by repeated squaring, rounded down at every step.
        r=[i*T//D]
        for _ in range(11):r.append(r[-1]**2//T)
        def lower(a):
            z=T
            while a:
                z=z*r[(a&-a).bit_length()-1]//T
                a&=a-1
            return z
        top=((i+1)**p*T+D**p-1)//D**p
        loss=max([(top*u+v-1)//v]+[((top-lower(a))*a+m-1)//m for a,m in keep])
        size=(i+1)*T//D
        marks=size-lower(p)+(s*loss+9999)//10000
        b=max(1,min(500,round(1000*marks/size)))
        bound=size*high(1000,1000-b)+marks*high(1000-b,b)
        worst=max(worst,bound)
    assert worst*10**6 < 910680*T*G,(p,worst/(T*G))
    print('PASS prime',p,'cells',D-first,'upper in billionths',1+worst*10**9//(T*G),flush=True)
def examples():
    rng=Random(334)
    count=0
    for n in range(1,9):
        P=[(p,(d*n+9999)//10000) for p,d in zip((2,3,5,7),(3200,1400,430,96))]
        mod=prod(p**d for p,d in P)
        for _ in range(4):
            A=[[rng.randint(-4,4) for j in range(n)] for i in range(n)]
            v=0
            for pi in parts(n):
                c=prod((-1)**(len(B)-1)*factorial(len(B)-1) for B in pi)
                if all(c%(p**d)==0 for p,d in P):
                    count+=1
                    continue
                v+=c*prod(sum(prod(A[i][j] for i in B)for j in range(n)) for B in pi)
            w=sum(prod(A[i][j]for i,j in enumerate(s)) for s in permutations(range(n)))
            assert (w-v)%mod==0
    assert count>0
    print('PASS 32 direct modular examples, skipped',count,'partition occurrences')
if __name__=='__main__':
 for p,s in zip((2,3,5,7),(3200,1400,430,96)):sweep(p,s)
 examples()

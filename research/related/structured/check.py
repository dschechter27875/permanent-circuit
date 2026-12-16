"""Exact tests for Sparse_Plus_Rank.tex. Standard library, Python 3.10+.
The small example runs the structured-minor and interpolation steps for three
labels per word and degree one. It is not an asymptotic implementation."""
from math import comb, prod, factorial
from itertools import permutations, combinations
from random import Random
from functools import lru_cache
if not __debug__: raise RuntimeError("Run with assertions enabled")

def bc(x,k):
    return comb(x,k) if x>=0 else (-1)**k*comb(k-1-x,k)

def parity_test():
    count=0
    for ell in range(1,25):
        for lo in range(ell+1):
            for hi in range(lo,ell+1):
                d=hi-lo
                coeff=[(-1)**lo*sum((-2)**k*bc(-lo,k-j) for k in range(j,d+1))
                       for j in range(d+1)]
                assert all(a%2**j==0 for j,a in enumerate(coeff))
                for w in range(lo,hi+1):
                    assert sum(a*bc(w,j) for j,a in enumerate(coeff))==(-1)**w
                count+=1
    print("Integral parity windows checked:",count)

# Phi_35(z)=(1-z)(1-z^35)/((1-z^5)(1-z^7)), degree 24.
p=[0]*25
for i in range(25):
    p[i]=int(i==0)-int(i==1)+sum(p[i-j] for j in [5,7] if i>=j)
    if i>=12:p[i]-=p[i-12]
assert p[-1]==1 and sum(p)==1
d=24
zero=(0,)*d
one=(1,)+(0,)*(d-1)
def red(a):return a if mod is None else a%mod
def scale(a,v):return tuple(red(a*x) for x in v)
def add(v,w):return tuple(red(x+y) for x,y in zip(v,w))
def total(it):
    y=zero
    for item in it:y=add(y,item)
    return y
def mul(v,w):
    z=[0]*(2*d-1)
    for i,x in enumerate(v):
        if x:
            for j,y in enumerate(w):
                if y:z[i+j]+=x*y
    for i in range(2*d-2,d-1,-1):
        if z[i]:
            for j,b in enumerate(p[:-1]):z[i-d+j]-=b*z[i]
    return tuple(red(x) for x in z[:d])
def product(it):
    z=one
    for a in it:z=mul(z,a)
    return z

def invdiff(i,j):
    # (z^i-z^j)^(-1) from (1-X)f(X) = 1-Phi_35(X).
    assert i!=j
    f=total(scale(p[k],Z[((j-i)*b)%35]) for k in range(1,25) for b in range(k))
    v=mul(Z[-i],f)
    assert mul(v,add(Z[i],scale(-1,Z[j])))==one
    return v

def scalar_per(A):
    return red(sum(prod(A[i][j] for i,j in enumerate(sig)) for sig in permutations(range(len(A)))))

def structured(row,col,blockrow,blockcol,B,U,V):
    # Enumerate local matchings and combine unmatched endpoint color totals.
    c=len(U[0])
    blank=(0,)*(2*c)
    table={blank:one}
    for b in (0,1):
        left=tuple(a for a in row if blockrow[a]==b)
        right=tuple(a for a in col if blockcol[a]==b)
        local={}
        for k in range(min(len(left),len(right))+1):
            for I in combinations(left,k):
                for J in permutations(right,k):
                    w=product(B[a][b] for a,b in zip(I,J))
                    if w==zero:continue
                    dp={blank:w}
                    for side,f,used,weights in [(0,left,I,U),(1,right,J,V)]:
                        for a in f:
                            if a in used:continue
                            nd={}
                            for key,x in dp.items():
                                for color,v in enumerate(weights[a]):
                                    if not v:continue
                                    i=side*c+color
                                    y=key[:i]+(key[i]+1,)+key[i+1:]
                                    nd[y]=add(nd.get(y,zero),scale(v,x))
                            dp=nd
                    for s,v in dp.items():local[s]=add(local.get(s,zero),v)
        out={}
        for a,x in table.items():
            for e,y in local.items():
                key=tuple(i+j for i,j in zip(a,e))
                out[key]=add(out.get(key,zero),mul(x,y))
        table=out
    return total(scale(prod(factorial(i) for i in a[:c]),v)
                 for a,v in table.items() if a[:c]==a[c:])

def example(n,rng):
    # Original S is diagonal. Row u has label x_u, column u its bitwise complement.
    # In one 3-dimensional cube, P(X)=-sum X_i, so E is the odd-distance matrix.
    # Reversing the column label makes its projection an equal-parity matrix.
    x=rng.sample(range(8),n)
    w=[rng.randrange(-3,4) for _ in x]
    u=[rng.randrange(-3,4) for _ in x]
    v=[rng.randrange(-3,4) for _ in x]
    ids=tuple(range(n))
    U=[[w[i]*int(x[i].bit_count()%2==j) for j in range(2)]+[u[i]] for i in ids]
    V=[[int(x[i].bit_count()%2==j) for j in range(2)]+[v[i]] for i in ids]
    original=[[w[i]*int(i==j)+u[i]*v[j] for j in ids] for i in ids]
    slope=[[zero]*n for _ in ids]
    ans=zero
    for a in (1,2,3):
        rows=[(i>>(a-1))&1 for i in x]
        cols=[1-b for b in rows]
        B=[[zero]*n for _ in ids]
        for i in ids:
            for j in ids:
                delta=x[i]^x[j]^7
                val=sum(y*z for y,z in zip(U[i],V[j]))
                if delta in (1,2,4):
                    k=delta.bit_length()
                    slope[i][j]=scale(w[i],Z[-k])
                    B[i][j]=scale(w[i],add(Z[(a-k)%35],scale(-1,one)))
                    val-=w[i]
                assert val==original[i][j]
                assert rows[i]==cols[j] or B[i][j]==zero
        def val(row,col):return structured(row,col,rows,cols,B,U,V)
        f=val(ids,ids)
        fp=total(mul(slope[i][j],val(ids[:i]+ids[i+1:],ids[:j]+ids[j+1:]))
                 for i in ids for j in ids if slope[i][j]!=zero)
        others=[k for k in (1,2,3) if k!=a]
        t=Z[a]
        L=product(mul(scale(-1,Z[b]),invdiff(a,b)) for b in others)
        D=total(invdiff(a,b) for b in others)
        summand=add(mul(add(one,scale(2,mul(t,D))),f),scale(-1,mul(t,fp)))
        ans=add(ans,mul(mul(L,L),summand))
    assert ans==scale(scalar_per(original),one),(original,ans)

if __name__=='__main__':
    parity_test()
    for mod in (None,2,4,6,35):
        rng=Random(734)
        Z=[one]
        z=(0,1)+(0,)*(d-2)
        for _ in range(34):Z.append(mul(Z[-1],z))
        assert mul(Z[-1],z)==one
        for n in [3,4,5]:
            for _ in range(4):example(n,rng)
        print("PASS", "integers" if not mod else "modulo "+str(mod), "12 structured interpolation examples")

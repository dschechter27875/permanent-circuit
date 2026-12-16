"""Exact small test of vertex enumeration and exponential reweighting.
The finite model has balanced row groups with capacities 1 each.
Even this integral RHS has fractional vertices. Objects include repeated groups.
Uses only the Python standard library.
"""
from itertools import combinations,combinations_with_replacement,product
from fractions import Fraction as F
if not __debug__:raise RuntimeError('Use Python without -O')
K=5
G=range(K)
objects=[((i,),True) for i in G]+[(b,False) for a in (1,2) for b in combinations_with_replacement(G,a)]
hashes=list(product(range(4),repeat=K))
def vertices():
    for cols in combinations(range(len(objects)),K):
        A=[[F(objects[j][0].count(i)) for j in cols]+[F(1)] for i in G]
        for a in G:
            b=next((j for j in range(a,K) if A[j][a]),None)
            if b is None:break
            A[a],A[b]=A[b],A[a]
            A[a]=[x/A[a][a] for x in A[a]]
            for j in G:
                if j!=a:A[j]=[x-y*A[j][a] for x,y in zip(A[j],A[a])]
        else:
            if min(row[-1] for row in A)>=0:
                # Double a vertex to get integral coordinates here.
                w=tuple((j,int(2*row[-1])) for j,row in zip(cols,A) if row[-1])
                assert all(sum(objects[c][0].count(i)*s for c,s in w)==2 for i in G)
                yield w
def contribution(B,e,h):
    k=[h[g] for g in B];m=min(k)
    slot=0 if m==0 and (e or len(B)==1) else 1 if m==0 else 2 if m==1 else 6-m
    out=[k.count(i) for i in range(4)]
    for s in range(7):
        x=[i for i in k if s==1 and i==0]
        y=[i for i in k if i>=(0,1,1,2,4,3,2)[s]]
        seen=(slot<s and s<=3) if slot<3 else (s>=4 and slot<s-1)
        out.extend([len(x),len(y),len(x)*seen,len(y)*seen,int(e and seen)])
    return tuple(out)
def run():
    V=sorted(set(vertices()))
    print('vertices',len(V),'fractional',sum(any(t%2 for j,t in v) for v in V))
    H=len(hashes)
    vectors=[]
    for B,e in objects:
        mat=[contribution(B,e,h) for h in hashes]
        mu=list(map(sum,zip(*mat)))
        vectors.append([[a*H-b for a,b in zip(r,mu)] for r in mat])
    # Z in units of 1/(2H) for one vertex, one hash.
    zz=[[max(abs(sum(t*vectors[j][i][k] for j,t in v)) for k in range(39)) for v in V] for i in range(H)]
    z=[[1<<((9*j+2*H-1)//(2*H)) for j in row] for row in zz]
    weights=[1]*len(V); picks=[]
    for it in range(8):
        candidates=[sum(a*b for a,b in zip(row,weights)) for row in z]
        i=candidates.index(min(candidates))
        assert candidates[i]*H<=sum(candidates)
        picks.append(i)
        weights=[a*b for a,b in zip(z[i],weights)]
    mx=max(sum(zz[i][k] for i in picks) for k in range(len(V)))
    best=max(min(zz[i][k] for i in picks) for k in range(len(V)))
    single=min(map(max,zz))
    assert best*len(picks)<=mx
    print('greedy list',[hashes[i] for i in picks])
    print('worst single-order optimum',F(single,2*H),'worst best-in-list',F(best,2*H),'max vertex mean',F(mx,2*H*len(picks)))
    print('PASS exact vertex and list tests. Small-instance exercise, independent of asymptotic constants.')
if __name__=='__main__':run()

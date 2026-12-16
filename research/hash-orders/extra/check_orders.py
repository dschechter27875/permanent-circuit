"""Finite tests of the order-list construction with a toy selector.
C=2, k=1, pivot 1/4, pooled sizes >=4, three row orders.
A direct set-partition computation supplies an independent oracle.
The LDL routine is adapted from the earlier two-table test.
"""
if not __debug__:raise RuntimeError("Run without -O")
from itertools import permutations, combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter,defaultdict
from math import prod,factorial,comb
from random import Random

def sign_weight(a):return (-1)**(a-1)*factorial(a-1)

def brute(A):
    return sum(prod(vec[j] for vec,j in zip(A,perm)) for perm in permutations(range(len(A))))
@lru_cache(maxsize=100)
def make_join(n,C,hi,mod):
    # Sparse arithmetic. A key is (degree in u, number of size-3 blocks).
    sizes=range(C+1,2*n+1)
    caps=(n,hi)
    zero=(0,)*len(caps)
    def red(x):return x if mod is None else x%mod
    def add(A,B,f=1):
        c=A.copy()
        for t,v in B.items():
            z=red(c.get(t,0)+f*v)
            if z:c[t]=z
            elif t in c:del c[t]
        return c
    def mul(A,B):
        c=defaultdict(int)
        for t,v in A.items():
            for s,w in B.items():
                if t[0]+s[0]>n:continue
                b=tuple(x+y for x,y in zip(t,s))
                if all(x<=y for x,y in zip(b,caps)):c[b]+=v*w
        return {t:red(v) for t,v in c.items() if red(v)}
    one={zero:1}
    def var(i):return {tuple(int(a==i) for a in range(len(caps))):1}
    def inv(d):
        assert d.get(zero)==1 and all(k==zero or k[0] for k in d)
        one_minus=add(one,d,-1)
        p=x=one
        for _ in range(n):
            p=mul(p,one_minus)
            if not p:break
            x=add(x,p)
        assert mul(x,d)==one
        return x
    M=[one]
    for t in range(1,2*n+1):
        p={}
        for a in sizes:
            if a<=t:p=add(p,mul(var(1) if a==3 else one,M[t-a]),comb(t-1,a-1)*sign_weight(a))
        M.append(p)
    S=[[add(one if i==j else {},mul(var(0),M[i+j])) for j in range(n+1)] for i in range(n+1)]
    L=[[{} for _ in range(n+1)] for _ in range(n+1)]
    D=[]
    for k in range(n+1):
        D.append(S[k][k])
        a=inv(D[-1])
        for i in range(k,n+1):L[i][k]=mul(S[i][k],a)
        for i in range(k+1,n+1):
            for j in range(k+1,n+1):
                S[i][j]=add(S[i][j],mul(L[i][k],S[k][j]),-1)
    @lru_cache(maxsize=5000)
    def diag(d):
        v=one
        for i in d:v=mul(v,D[i])
        return v
    def change(tab):
        v={d:{zero:w} for d,w in tab.items() if w}
        for j in range(n):
            u={}
            for d,val in v.items():
                for b in range(d[j]+1):
                    if not L[d[j]][b]:continue
                    key=d[:j]+(b,)+d[j+1:]
                    z=mul(val,L[d[j]][b])
                    if z:u[key]=add(u.get(key,{}),z)
            v=u
        return v
    def join(F,G):
        X,Y=change(F),change(G)
        return red(sum(mul(mul(X[d],Y[d]),diag(tuple(sorted(d)))).get((n,q),0)
                       for q in [hi]
                       for d in X.keys() & Y.keys()))
    return join

def partitions(n):
    if n==0:
        yield ()
        return
    for pi in partitions(n-1):
        yield pi+((n-1,),)
        for j,t in enumerate(pi):
            yield pi[:j]+(t+(n-1,),)+pi[j+1:]

def plus(a,b):return tuple(x+y for x,y in zip(a,b))
def minus(a,b):return tuple(x-y for x,y in zip(a,b))
def test(A,mod):
    n=len(A);rows=range(n);full=(1<<n)-1
    red=lambda x:x%mod if mod else x
    hashes=[(0,1,2,3),(3,2,1,0),(1,3,0,2)]
    def key(h,i):return hashes[h][i%4]
    # event (block, deferred flag). All orders use the minimum key.
    def slot(h,B,e):
        m=min(key(h,i) for i in B)
        return 0 if m==0 and (e or len(B)==1) else 1 if m==0 else 2 if m==1 else 6-m
    def regs(h,i,s):
        r=key(h,i)
        if s==0:return 0,1
        if s==1:return int(r==0),int(r>0)
        if s in (2,3):return 0,int(r>=s-1)
        return 0,int(r>=8-s)
    # s=0...3 left, 4...6 right. Store processed Y count, including on right.
    @lru_cache(None)
    def vector(B,e):
        v=[int(not e and len(B)==a) for a in (1,2)]
        for h in range(3):
            t=slot(h,B,e)
            for s in range(7):
                ok=(t<s and s<=3) if t<3 else (s>=4 and t<s-1)
                v.extend([sum(regs(h,i,s)[k] for i in B) if ok else 0 for k in (0,1)])
                v.append(int(ok and e))
        return tuple(v)
    zero=tuple(0 for _ in vector((0,),False))
    @lru_cache(None)
    def peaks(v,q):
        peak=[]
        for h in range(3):
            w=1
            for s in range(7):
                j=2+21*h+3*s
                x,y,m=v[j:j+3]
                a,b=(sum(regs(h,i,s)[k] for i in rows) for k in (0,1))
                w=max(w,comb(a,x)*comb(b,y)*sum(comb(n,u)*comb(m,u) for u in range(q+1)))
            peak.append(w)
        return tuple(peak)
    @lru_cache(None)
    def wgt(B):
        return red(sign_weight(len(B))*sum(prod(A[i][j] for i in B) for j in rows))
    oracle=defaultdict(int); budget=defaultdict(int)
    for pi in partitions(n):
        b3=sum(len(B)==3 for B in pi)
        v=zero
        for B in pi:
            if len(B)<=2:v=plus(v,vector(B,False))
            else:
                for i in B:v=plus(v,vector((i,),True))
        b1,b2=v[:2];prof=(b1,b2,b3)
        q=b3+(n-b1-2*b2-3*b3)//4
        oracle[v,b3]+=prod(wgt(B) for B in pi)
        budget[prof]=max(budget[prof],min(peaks(v,q)))
    assert red(sum(oracle.values()))==red(brute(A))
    @lru_cache(None)
    def side(h,right,q):
        events=sorted((slot(h,B,e),B,e) for e in [False,True]
                      for a in ([1] if e else [1,2]) for B in combinations(rows,a)
                      if (slot(h,B,e)>=3)==right)
        states={ (0,zero,(0,)*n):1 }
        for s,B,e in events:
            delta=vector(B,e);mask=sum(1<<i for i in B)
            out=defaultdict(int,states)
            for (m,v,d),val in states.items():
                if m&mask:continue
                nv=plus(v,delta)
                for j in rows if e else [None]:
                    z=d if not e else d[:j]+(d[j]+1,)+d[j+1:]
                    if sum(x>0 for x in z)>q:continue
                    a=(m|mask,nv,z)
                    out[a]=red(out[a]+val*(A[B[0]][j] if e else wgt(B)))
            states=out
        tab=defaultdict(dict)
        for (m,v,d),val in states.items():tab[m,v][d]=val
        return tab
    got=naive=overlap=later=0
    for (v,b3),target in oracle.items():
        b1,b2=v[:2];q=b3+(n-b1-2*b2-3*b3)//4
        hits=[h for h,w in enumerate(peaks(v,q)) if w<=budget[b1,b2,b3]]
        overlap+=int(len(hits)>1);later+=int(hits[0]>0)
        join=make_join(n,2,b3,mod)
        for h in hits:
            L,R=side(h,False,q),side(h,True,q)
            subtotal=0
            for (m,u),F in L.items():
                G=R.get((full^m,minus(v,u)))
                if G:subtotal+=join(F,G)
            assert red(subtotal)==red(target),(v,h,b3,target,subtotal)
            if h==hits[0]:got+=subtotal
            naive+=subtotal
    assert red(got)==red(brute(A))
    return len(oracle),overlap,later,int(red(got)!=red(naive))
if __name__=='__main__':
    rng=Random(513)
    count=0;s=[0]*4
    for n in range(1,8):
        for mod in (None,4,6,2):
            A=[[rng.randint(-3,4) for _ in range(n)] for _ in range(n)]
            s=plus(s,test(A,mod));count+=1
        print('PASS through n',n,'cumulative (cells, multiple hits, first fails, naive errors)',s,flush=True)
    assert min(s)>0
    print('PASS',count,'matrices. Toy thresholds come from the oracle. Only realized cells are sampled.')

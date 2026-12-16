"""Independent exact demonstration of the ABP join. Python 3, standard library.

This small-instance generator uses one fixed cutoff (1) and sums over all profiles.
It retains only u, since no profile is requested. It has no asymptotic guarantee.
It actually emits a directed acyclic graph with edge labels 1, -1 and input entries.
"""
from itertools import permutations, product
from math import comb, factorial
from random import Random

if not __debug__:
    raise RuntimeError("Run without -O")

# Vertex 0 is the source. None means no path. Every other vertex
# holds a tuple of (predecessor, label) pairs. No scalar edge weights.
class Graph:
    def __init__(self):
        self.V = [()]
    def vertex(self, *incoming):
        assert 1 <= len(incoming) <= 2
        assert all(0 <= p < len(self.V) for p,_ in incoming)
        assert len({p for p,_ in incoming}) == len(incoming)
        self.V.append(incoming)
        return len(self.V)-1
    def scale(self, x, a):
        if x is None or a == 0: return None
        if isinstance(a,tuple) or a == -1: return self.vertex((x,a))
        if a == 1: return x
        if a < 0: return self.scale(self.scale(x,-a),-1)
        p = self.scale(x,a//2)
        q = self.add(p,p)
        return self.add(q,x) if a%2 else q
    def add(self, x, y):
        if x is None: return y
        if y is None: return x
        if x == y: x = self.vertex((x,1))
        return self.vertex((x,1),(y,1))
    def pair(self, R, ports):
        # Seed the reverse trace with every coefficient-matched left port.
        d = [None]*len(R.V)
        for left,right in ports:
            if left is not None and right is not None:
                d[right] = self.add(d[right],left)
        for w in range(len(R.V)-1,0,-1):
            if d[w] is not None:
                for v,l in R.V[w]:
                    d[v] = self.add(d[v],self.scale(d[w],l))
        assert d[0] is not None
        self.vertex((d[0],1))
    def evaluate(self,A):
        v = [1]
        for inc in self.V[1:]:
            v.append(sum(v[j]*(A[l[0]][l[1]] if isinstance(l,tuple) else l) for j,l in inc))
        return v[-1]
    def terms(self):
        # Sum path words after sorting commuting input variables. Only keep live ports.
        refs = [0]*len(self.V)
        for inc in self.V:
            for j,_ in inc: refs[j] += 1
        out = [{():1}]
        for inc in self.V[1:]:
            a = {}
            for j,l in inc:
                for mon,c in out[j].items():
                    if isinstance(l,tuple):
                        mon = tuple(sorted(mon+(l,)))
                    else: c *= l
                    a[mon] = a.get(mon,0)+c
                refs[j] -= 1
                if not refs[j]: out[j] = None
            out.append({m:c for m,c in a.items() if c} if refs[len(out)] or len(out)+1 == len(refs) else None)
        return out[-1]

def factors(n):
    # Truncated integer series. Use exact coefficient arithmetic only.
    z = (0,)*(n+1)
    one = (1,)+z[1:]
    def add(a,b): return tuple(x+y for x,y in zip(a,b))
    def sub(a,b): return tuple(x-y for x,y in zip(a,b))
    def mul(a,b):
        return tuple(sum(a[k]*b[i-k] for k in range(i+1)) for i in range(n+1))
    def total(values):
        r = z
        for a in values: r = add(r,a)
        return r
    I = range(n+1)
    M = [1]
    for t in range(1,2*n+1):
        M.append(sum(comb(t-1,a-1)*(-1)**(a-1)*factorial(a-1)*M[t-a] for a in range(2,t+1)))
    Q = [[(0,M[i+j])+z[2:] if n else z for j in I] for i in I]
    L = [[one if i==j else z for j in I] for i in I]
    D = []
    for j in I:
        def step(x):
            return [sub(Q[i][j],total(mul(x[h],Q[i][h]) for h in range(j))) for i in I]
        x = [z]*(n+1)
        for _ in I: x = step(x)
        assert step(x)==x
        D.append(add(one,x[j]))
        inv = z
        for _ in I: inv = add(one,mul(sub(one,D[j]),inv))
        assert mul(inv,D[j])==one
        for i in range(j+1,n+1): L[i][j] = mul(x[i],inv)
    for i,j in product(I,repeat=2):
        assert total(mul(mul(L[i][k],D[k]),L[j][k]) for k in I)==add(Q[i][j],one if i==j else z)
    return L,D

def table(n, rows, L, D, diagonal):
    W = Graph()
    T = {((0,)*n,0):0}
    def scatter(k,v):
        if v is not None: U[k] = W.add(U.get(k),v)
    for i in rows:
        U = {}
        for (a,t),x in T.items():
            for j in range(n):
                b = a[:j]+(a[j]+1,)+a[j+1:]
                y = W.scale(x,(i,j))
                scatter((a,t),y) # ordinary singleton
                scatter((b,t),y) # deferred
        T = U
    for i in range(n):
        U = {}
        for (a,t),x in T.items():
            for j in range(a[i]+1):
                b = a[:i]+(j,)+a[i+1:]
                for k,r in enumerate(L[a[i]][j][:n+1-t]):
                    if r: scatter((b,t+k),W.scale(x,r))
        T = U
    if diagonal:
        for i in range(n):
            U = {}
            for (a,t),x in T.items():
                for k,r in enumerate(D[a[i]][:n+1-t]):
                    if r: scatter((a,t+k),W.scale(x,r))
            T = U
    return W,T

def build(n):
    L,D = factors(n)
    G,P = table(n,range(n//2),L,D,True)
    R,Q = table(n,range(n//2,n),L,D,False)
    G.pair(R,((p,Q.get((a,n-t))) for (a,t),p in P.items()))
    return G

def brute(A):
    n = len(A)
    z = 0
    for p in permutations(range(n)):
        x = 1
        for i,j in enumerate(p): x *= A[i][j]
        z += x
    return z

def test():
    rng = Random(1717)
    for n in range(9):
        G = build(n)
        cases = 0
        for _ in range(9):
            A = [[rng.randint(-4,4) for _ in range(n)] for _ in range(n)]
            assert G.evaluate(A) == brute(A)
            cases += 1
        if n==3:
            for v in product(range(2), repeat=n*n):
                A=[v[n*i:n*i+n] for i in range(n)]
                assert G.evaluate(A)==brute(A)
                cases+=1
        if n<=8:
            assert G.terms()=={tuple(enumerate(p)):1 for p in permutations(range(n))}
        print('PASS n =',n,'vertices =',len(G.V),'edges =',sum(map(len,G.V)),'cases =',cases,'symbolic =',n<=8,flush=True)
    print('PASS fixed-cutoff illustration. Graph sizes here do not test the asymptotic bound.')

if __name__=='__main__': test()

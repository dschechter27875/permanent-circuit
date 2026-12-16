"""Exact rational price checks for three row classes."""
from pathlib import Path
from fractions import Fraction as Q
if not __debug__:raise RuntimeError("Enable assertions")
from math import lcm,comb,gcd,factorial
import json
from collections import defaultdict
from functools import cmp_to_key
def full(P):
 N=len(P)
 D=sum(P)*lcm(*range(1,N+1))*3**N
 E=defaultdict(int);ini=[0,0,0]
 for a,m in enumerate(P,1):
    if not m:continue
    U=D*m//(sum(P)*3**a*a)
    for i in range(a+1):
      for j in range(a+1-i):
        k=a-i-j
        T=sorted({(i,j,k),(j,k,i),(k,i,j)})
        n=U*comb(a,i)*comb(a-i,j)
        w=min(T,key=lambda z:(z[1],z[0]))
        ini=[x+n*y for x,y in zip(ini,w)]
        if len(T)==1:continue
        A,B,C=T
        if (B[0]-A[0])*(C[1]-A[1])<(C[0]-A[0])*(B[1]-A[1]):T=[A,C,B]
        for u,v in zip(T,T[1:]+T[:1]):
            x=v[0]-u[0];y=v[1]-u[1]
            d=gcd(x,y)
            E[x//d,y//d]+=d*n
 def cmp(u,v):
    a,b=u;c,d=v
    j=(b<0 or b==0 and a<0)-(d<0 or d==0 and c<0)
    if j:return j
    return b*c-a*d
 v=tuple(ini);out=[]
 for x,y in sorted(E,key=cmp_to_key(cmp)):
    out.append(v)
    n=E[x,y];v=(v[0]+n*x,v[1]+n*y,v[2]-n*(x+y))
 assert v==tuple(ini) and sum(v)==D
 return D,out
# Alternating arctangent series and Machin's identity
def at(q,n):return sum(Q((-1)**i,(2*i+1)*q**(2*i+1))for i in range(n))
PLO=16*at(5,14)-4*at(239,5);PHI=16*at(5,15)-4*at(239,4)
assert 3<PLO<PHI<4
def cosbound(x,up):
    # Monotone on [0,pi]. Round the argument outward before Taylor evaluation.
    assert 0<=x<=Q(1,2)
    R=10**13;v=x*(PLO if up else PHI)*R
    t=int(v)+(not up)
    assert 0<=t<=2*R
    k=8 if up else 7
    return sum(Q((-1)**i*t**(2*i),factorial(2*i)*R**(2*i))for i in range(k+1))
def symmetric(t,up):
    return (1+2*cosbound(abs(t-Q(1,3)),up))/3
def cyclic2(v,D,up=False):
    return (3+2*sum(cosbound(2*abs(Q(x,D)-Q(1,3)),up)for x in v))/9
def run():
    assert Q(95224528,10**8)<symmetric(Q(5,11),False)
    assert symmetric(Q(5,11),True)<Q(95224530,10**8)
    assert 2**190449*100000**200000>193488**200000
    assert Q(190449,200000)<Q(95224528,10**8)
    assert Q(91068,10**5)<symmetric(Q(1,2),False)
    assert symmetric(Q(1,2),True)<Q(91069,10**5)
    print('PASS 5:3:3 rate between .95224528 and .95224530. Strict base > 1.93488')
    P=json.loads(Path(__file__).with_name('profile.json').read_text())
    assert len(P)==86 and min(P)>=0 and sum(P)==10**12 and all(type(m)==int for m in P)
    D,V=full(P)
    assert len(V)==5184 and all(12*min(v)>D and 2*max(v)<D and sum(v)==D for v in V)
    # Strict convexity of the computed polygon, counterclockwise
    for i,p in enumerate(V):
        q=V[i-1];r=V[i-2]
        assert (p[1]-q[1])*(q[0]-r[0])>(p[0]-q[0])*(q[1]-r[1])
    a,v=min((cyclic2(v,D),v) for v in V)
    assert a>Q(91107907,10**8)**2 and cyclic2(v,D,True)<Q(91107909,10**8)**2
    assert Q(91107907,10**8)>Q(911079,10**6)
    assert 188045**1000000 < (100000**1000000<<911079)
    print('PASS',len(V),'vertices, bounds (.91107907,.91107909), strict base > 1.88045')
    print('one minimizing candidate at scale 10^12',*[i*10**12//D for i in v])
    assert (25**100000<<91073)<47**100000<(25**100000<<91074)
    print('PASS 0.91073 < log2(1.88) < 0.91074')
if __name__=='__main__':run()

"""Exact certificates for two profile tests and four factorial valuations."""
from fractions import Fraction as Q
from functools import lru_cache

if not __debug__:raise RuntimeError('Enable assertions')
cap=Q(910726,10**6)
@lru_cache(None)
def logbounds(t):
 assert t>=1
 k=0
 while t>=2:
    t/=2
    k+=1
 def ln(v):
    w=(v-1)/(v+1)
    low=sum(2*w**(2*j+1)/(2*j+1) for j in range(15))
    return low,low+2*w**31/(31*(1-w*w))
 a,b=ln(t);g,h=ln(Q(2))
 return k+a/h,k+b/g
def means():
 A,L=Q(1137504,10**6),Q(263034,10**6)
 assert logbounds(Q(11,5))[1]<A and logbounds(Q(6,5))[0]>L
 b=Q(317,40)
 assert (A*(1-1/b)/cap)**277 * (A/(L*b))**40 < 1
 q=Q(11648,10**5)
 def H(x):
    return x*logbounds(1/x)[1]+(1-x)*logbounds(1/(1-x))[1]
 assert H(q)+H(2*q)/2 < cap
 assert cap < logbounds(Q(1879992,10**6))[0]
 print('PASS two profile rates below .910726, base below 1.879992',flush=True)
def vp(a,p):
 t=a-1;s=0
 while t:
    t//=p
    s+=t
 return s
def envelope(p):
 # None stands for an infinite exponent, bounding the loss by u^p.
 B=1024;J=0
 while p**(J+1)<=B:J+=1
 top=1/(sum(Q(1,p**j) for j in range(1,J+1))-Q(J,B))
 d=[(None,top)]
 for a in range(B-1,p,-1):
    g=Q(a,vp(a,p))
    if g>top:
        top=g;d.append((a,g))
 return d
@lru_cache(None)
def price(t):
 # Upper bounds in 1/100000 units via a rational log series
 a,b=t.numerator,t.denominator
 assert 0<2*a<=b
 def upper(u,v):
    return Q(int(logbounds(Q(u,v))[1]*100000)+1,100000)
 return upper(b,b-a),upper(b-a,a)
def tangent(m,u,k):
 if k is None:return Q(0)
 return m**(k-1)*(m+k*(u-m))
def test(p,delta):
 T=1024;env=envelope(p)
 worst=0;count=0
 for i in range(932,T):
    # Below 932/1024 the raw region length suffices.
    assert Q(932,T)<Q(91068,100000)<logbounds(Q(187994,100000))[0]
    m=Q(2*i+1,2*T)
    # Numerical selection of a rational slope only. No floats used to verify it.
    x=float(m)
    mark=x-x**p+float(delta)*max(float(r)*(x**p-(x**a if a else 0)) for a,r in env)
    t=Q(max(1,min(500,round(1000*mark/x))),1000)
    J,L=price(t)
    for a,r in env:
      v=delta*r
      for u in [Q(i,T),Q(i+1,T)]:
        # (1-v)u^p + v u^a. When 1-v is negative use a secant for u^p.
        low=(1-v)*(tangent(m,u,p) if v<=1 else u**p)+v*tangent(m,u,a)
        cost=u*J+(u-low)*L
        assert u-low>=0
        assert cost<Q(91068,100000),(p,a,i,float(cost),float(delta),t)
        worst=max(worst,cost);count+=1
 print('PASS',p,'delta',delta,'forms',len(env),'endpoints',count,
       'upper rounded up in billionths',int(worst*10**9)+1,flush=True)
if __name__=='__main__':
 for p,d in [(2,3200),(3,1400),(5,430),(7,96)]:test(p,Q(d,10000))
 means()

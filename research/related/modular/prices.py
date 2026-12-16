"""Verify the five-row dichotomy by integer powers and no floating point."""
from fractions import Fraction as Q
from math import comb
from functools import lru_cache
if not __debug__:raise RuntimeError('Enable assertions')
S=10**6
prices=[(2,2112,108866,495776,143201),(4,60228,58543,420287,10438),
 (5,161202,20795,325917,12129),(10,224805,8541,276973,14734),
 (16,289312,1360,233127,58744)]
D=Q(894,1000)
def win(a):
 return Q(sum(comb(a,i)*comb(a-i,j)*max(i,j,a-i-j)
            for i in range(a+1) for j in range(a+1-i)),a*3**a)
@lru_cache(None)
def lam(a):
 if a==1:return Q(0)
 v=Q((a-1)**(a-1),a**a)
 l,r=0,S
 while r-l>1:
    m=(l+r)//2
    if Q(m,S)**(a-1)>=v:r=m
    else:l=m
 assert Q(r,S)**(a-1)>=v
 return Q(r,S)
@lru_cache(None)
def hi(x):
 # Least grid point with 2^point >= x, proved by integer powers.
 G=10000
 assert x>=1
 a,b=x.numerator**G,x.denominator**G
 e=max(0,a.bit_length()-b.bit_length())
 if (b<<e)<a:e+=1
 assert a<=b<<e
 return Q(e,G)
@lru_cache(None)
def line(j):
 C,z,q,f,t=j; z=Q(z,S);q=Q(q,S);f=Q(f,S)
 assert 0<z<Q(1,2) and 0<q<f and (1-q)*(f-q)>=q*q and t>0
 return hi(1/((1-z)*(1-q))),hi((1-z)/z),hi(f/(f-q))/2,hi((1-q)*(f-q)/q**2)
def fee(a,j):
 C,z,q,f,t=j
 R,L,B,H=line(j)
 return R+(L*lam(a) if a and a<=C else B+(H/a if a else 0))
def rho(a):
 return (win(a) if a else Q(1,3))-Q(5,11)-sum(Q(j[-1],S)*(fee(a,j)-D)for j in prices)
def run():
 for j in prices:print('C',j[0],'A,L,B,T in 1/20000 units',*[int(20000*x) for x in line(j)])
 for i in range(18):print('size',i or 'infinity','slack in millionths rounded down',int(S*rho(i)))
 assert all(rho(i)>Q(5,10000) for i in range(18))
 # entropy E: 2^(33 E) = 11^33/(5^5*6^6*3^6*8^16)
 a,b=11**33,5**5*6**6*3**6*8**16
 assert (b**10000 << (33*8949))<a**10000<(b**10000 << (33*8950))
 assert 18595**33000*b**1000>10000**33000*a**1000
 print('PASS all 18 rows including infinity. Mask rate 0.8949 < E < 0.895 and 2^E < 1.8595')
if __name__=='__main__':run()

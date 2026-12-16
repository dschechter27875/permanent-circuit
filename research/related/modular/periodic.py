"""Exact bases and crossing tests using integer and rational arithmetic."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random
if not __debug__:raise RuntimeError('Enable assertions')
def c(b,t):return 2*(t//b)+(t%b!=0)
def g(b,t):return 2*(t//b)+min(2,t%b)
def check(v,Z,fee,base):
    assert 0<v<1 and fee>0 and Z**fee.denominator < base**fee.denominator*v**fee.numerator
    print('PASS v',v,'upper Z',Z,'fee',fee,'strict base below',base)
def bound(b,v):return (1+(b-1)*v)/(1-v**2)
def verify():
    v=Q(1,49)
    check(v,bound(8,v),Q(1,8),Q(185972,100000))
    Z=1+7*v+Q(1,343)+v*v*bound(9,v)
    check(v,Z,Q(1,8)+Q(11,7200),Q(18794,10000))
    v=Q(1,56)
    check(v,bound(9,v),Q(1,8)-Q(11,7200),Q(18794,10000))
    assert Q(1,8)+Q(75,1000)/56 < Q(1277,10000)
    check(Q(1,49),bound(8,Q(1,49)),Q(1277,10000),Q(1879992,1000000))
    for b in [8,9]:
        for x in range(151):
            assert 0<=c(b,x+1)-c(b,x)<=1
            for y in range(151):
                assert c(b,x)+c(b,y)<=g(b,x+y)<=g(b,x)+g(b,y)
    print('PASS finite charge checks')
def crossing(w,blocks,kind):
    n=len(w);x=[0]*max(1,(max(w)+1));y=[w.count(j) for j in range(len(x))]
    fee=lambda v:sum(c(b,t)for b in kind for t in v)
    T=sum(g(b,t)for b in kind for t in blocks)
    assert fee(y)<=T
    i=0
    while i<n and 2*fee(x)<=T:
        j=w[i];old=fee(x);x[j]+=1;y[j]-=1;i+=1
        assert old<=fee(x)<=old+len(kind)
        assert fee(x)+fee(y)<=T
    assert 2*fee(y)<=T and 2*fee(x)<=T+2*len(kind)
    return i
if __name__=='__main__':
    verify()
    rng=Random(55)
    cases=0
    for k in range(1,101):
        sizes=[rng.choice([7,8,9,10,17,23,40,45]) for i in range(k)]
        seq=[rng.randint(0,8) for t in sizes]
        data=[v for v,t in zip(seq,sizes)for j in range(t)]
        rng.shuffle(data)
        for kind in [(8,),(9,),(8,9)]:
            crossing(data,sizes,kind);cases+=1
    print('PASS',cases,'crossing examples including shared columns')

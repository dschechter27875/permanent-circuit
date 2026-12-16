"""Rational certificate for the 5,22 schedule obstruction. Python 3.10+.
Run python3 other_cases.py. No external packages or floating point decisions.
"""
from fractions import Fraction as F
from functools import lru_cache

if not __debug__:
    raise RuntimeError('Assertions must be enabled.')
ONE = F(1)
P, Q = F(109,200), F(91,200)
TARGET = F(933,1000)
SCALE = 10**12
LOG2_HI = F(693147181,10**9)

def series(z):
    return 2 * sum(z**j / j for j in range(1,20,2))

# log(2) is the atanh series at 1/3. The geometric majorant
# uses 1/j <= 1/21 in the omitted terms.
z0 = F(1,3)
assert series(z0)+2*z0**21/(21*(1-z0**2)) < LOG2_HI

@lru_cache(None)
def info(p):
    """Return a rational <= p log_2(1/p) using positive lower sums."""
    assert 0 <= p <= 1
    if not p: return F(0)
    a,b=p.denominator,p.numerator
    k=a.bit_length()-b.bit_length()
    if a < (b<<k): k-=1
    b <<= k
    assert b <= a < 2*b
    # Round z=(a-b)/(a+b) down. Floor every log series term.
    z=(a-b)*SCALE//(a+b)
    L=0
    power=z
    for j in range(1,20,2):
        L += (2*power)//j
        power = power*z*z//(SCALE*SCALE)
    ans=p*(k+F(L,SCALE)/LOG2_HI)
    return F((ans*SCALE)//1,SCALE)

@lru_cache(None)
def H(p):
    return info(p)+info(1-p)

def h_range(lo,hi):
    assert 0 <= lo <= hi <= 1
    return min(H(lo),H(hi))

def nodes(b,delta):
    """Rational distributions on 1,...,b-1. Return lower bounds for rank."""
    q=delta/b
    out=[(F(0),F(0))]
    for w in map(F,('0','1/2','2/3','3/4','4/5','5/6','6/7','7/8','9/10','19/20','1')):
        raw=[w**i for i in range(b-1)]
        total=sum(raw)
        pi=[v/total for v in raw]
        t=sum((i+1)*v for i,v in enumerate(pi))/b
        out.append((t,H(q)+q*sum(map(info,pi))))
    assert out[-1][0]==F(1,2)
    assert all(t<u and h<=k for (t,h),(u,k) in zip(out,out[1:]))
    return out

N5=nodes(5,P)
N22=nodes(22,Q)

def column(nodes,t0,t1):
    assert 0 <= t0 <= t1 <= 1
    t=min(t0,1-t1)
    for (a,v),(b,w) in zip(nodes,nodes[1:]):
        if a <= t <= b: return v+(w-v)*(t-a)/(b-a)
    raise ArithmeticError('t is outside [0,1/2]')

def mask(x0,x1,y0,y1,which):
    assert 0 <= x0 <= x1 <= 1 and 0 <= y0 <= y1 <= 1
    a=0 if which==5 else 4
    b=0 if which==22 else 21
    u0,u1=P*(1-x1)**a,P*(1-x0)**a
    v0,v1=Q*(1-y1)**b,Q*(1-y0)**b
    return ((1-max(x1,y1))*h_range(u0+v0,u1+v1)
            +max(F(0),y0-x1)*h_range(u0,u1)
            +max(F(0),x0-y1)*h_range(v0,v1))

def bound(l,r,which):
    if which==22:
        # 3x + y = 21/25
        x0,x1=7*l/25,7*r/25
        y0,y1=21*(1-r)/25,21*(1-l)/25
        h=column(N22,y0,y1)
    else:
        assert which==5
        x0=x1=F(1,2)
        y0,y1=l,r
        h=column(N5,x0,x1)
    return mask(x0,x1,y0,y1,which)+h

def check(which):
    todo=[(F(0),ONE,0)]
    leaves=0
    floor=F(9)
    maxdepth=0
    while todo:
        l,r,d=todo.pop()
        v=bound(l,r,which)
        if v>TARGET:
            leaves+=1
            floor=min(floor,v)
            maxdepth=max(maxdepth,d)
        else:
            assert d<28,(which,l,r,v)
            mid=(l+r)/2
            todo.extend([(l,mid,d+1),(mid,r,d+1)])
    print('deferred',which,'leaves',leaves,'depth',maxdepth,
          'lower bound x 10^9 rounded down',int(floor*10**9))

def diagonal_test():
    # Each small or large load has one allowed mate in the chosen alphabet.
    I=list(range(1,5))+list(range(5,18))
    for r in I:
        s=5-r if r<5 else 22-r
        assert [t for t in I if r+t in (5,22)]==[s]
    # Prefix and suffix have equal expected mass in the mixed histogram.
    q5,q22=P/5,Q/22
    pm=[1-q5-q22]+[q5/4]*4+[q22/13]*13
    assert sum(pm)==1 and sum(i*v for i,v in enumerate(pm))==F(1,2)
    h=sum(map(info,pm))
    assert h>TARGET
    print('both deferred','lower bound x 10^9 rounded down',int(h*10**9))

if __name__=='__main__':
    diagonal_test()
    for which in [22,5]: check(which)


    print('PASS exponent',TARGET)

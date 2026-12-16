"""Exact integer and rational comparisons in the order-list argument. No log evaluation."""
from fractions import Fraction as F
if not __debug__:raise RuntimeError('Use Python without -O')
D=F(944517640,10**9)
for k,l,m,t,upper,rlog,degree,s,nb,loss,num,den,base in [
    (29,31,12,11,F(1,10**9),30,45,54,180,F(3,10**7),4273,4524,1924546000),
    (37,39,15,15,F(2,10**13),43,56,69,230,F(1,10**10),174919,185194,1924545315)]:
    K,L,M,tau,N=10**k,10**l,10**m,F(1,10**t),10**s
    assert 10**12<=M and M%10**12==0 and K<=N
    assert ((K+1)**86+1)<=2**12000 and 12000*K<=120*L
    assert K*tau**2==10**7
    assert 2*50*M<2**57
    # Replace ln(2) by 1 to bound the log2 moment contribution.
    assert 57+500**2*85**2/(4*K*tau**2)<110
    assert 120+110<500
    assert 85*(F(1,M)+tau)<=upper and F(1,upper)<=2**rlog
    assert (2+upper)*F(3,2)<4 # ln 2 > 2/3 by the artanh series
    checkpoints=2*M+4
    A=3*L*checkpoints+85
    assert 5*A+10000<=10**degree
    assert N+1<=2**nb
    total=640*tau+(2*rlog+4)*upper+F(nb*10**degree,N)
    assert total<loss and D+loss<F(num,den)
    assert 2**num * 10**(9*den) < base**den
    print('PASS n >= 10^%d, rate overhead <= %s < %s, decimal numerator %d'%(s,total,loss,base))
assert D+F(254,10**12)<F(174919,185194)
print('PASS rate comparisons, conditional on the stated combinatorial bounds.')

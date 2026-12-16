import verify,replay,json,sys
from fractions import Fraction as F
from math import ceil
if not __debug__:raise RuntimeError('Assertions required')
Q=10**12
def base(n):
    b=ceil(2**(n/Q)*Q)
    for engine in verify,replay:
        assert F(engine.log(b-1,Q),engine.H)<F(n,Q)<-F(engine.log(Q,b),engine.H)
    return b
if __name__=='__main__':
    for n in [938960000000,938900000000,935802890431,935000000000,934500000000,850290853992,851045840262,850549144251,842435303878]+[int(x) for x in sys.argv[1:]]:
        print(n,base(n))
    for b,t in [(191,933572638261),(188,910732661902)]:
        for e in verify,replay:
            assert t*e.H<-Q*e.log(100,b) and Q*e.log(b,100)<(t+1)*e.H
        print('log2',b,'/100 between',t,'and',t+1,'trillionths')

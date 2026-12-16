"""One tagged row and the exact distribution of the other a-1 votes."""
from collections import defaultdict
from fractions import Fraction as Q
from pathlib import Path
import json
if not __debug__:raise RuntimeError("Enable assertions")
def six(P,w=4,v=3):
    # Coordinates are scores of party 0 relative to parties 1 and 2.
    inc=[(j,k)for d in (w,v)for j,k in [(d,d),(-d,0),(0,-d)]]
    state={(0,0):1};tot=[Q(0),Q(0)]
    for a,p in enumerate(P,1):
        assert sum(state.values())==6**(a-1)
        if p:
            for t,s in enumerate((w,v)):
                b=0
                for (i,j),val in state.items():
                    if i>=-s and j>=-s:b+=val*(6//(1+(i==-s)+(j==-s)))
                tot[t]+=Q(p*b,sum(P)*6**a)
        if a==len(P):break
        new=defaultdict(int)
        for (i,j),val in state.items():
            for x,y in inc:new[i+x,j+y]+=val
        state=new
    return tot
if __name__=='__main__':
 P=json.loads(Path(__file__).with_name('profile.json').read_text())
 assert len(P)==86 and min(P)>=0 and sum(P)==10**12
 h,l=six(P)
 for value in (h,l):print(value,'floor at scale 10^12',int(value*10**12))
 assert int(h*10**7)==5257815 and int(l*10**7)==4703205
 from geometry import symmetric
 assert (symmetric(h,False)+symmetric(l,False))/2>Q(9105164,10**7)
 assert (symmetric(h,True)+symmetric(l,True))/2<Q(9105166,10**7)
 assert 400**400 < (106**106 * 294**294 << 334)
 print("PASS mean radial bound in (.9105164, .9105166)")
 print('PASS exact 4 and 3 vote distributions')

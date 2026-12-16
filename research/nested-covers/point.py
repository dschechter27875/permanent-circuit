import json
import verify,replay
from math import ceil
import sys
def propose(plan,pr,acc=.00001,lo=.133):
 from promote import get,T
 t,G,od=get(plan,pr,acc,lo)
 U=[[round(float(i)*T)for i in s]for s in t]
 W=[[int(max(1,round(float(i)*10**21)))for i in row]for row in od]
 return [plan,U,W]
def verify1(obj,w):
 plan,cuts,o=obj;N=0;v=0
 assert len(cuts)==2 and len(w)==86 and sum(w)==10**12 and min(w)>=0
 for i,s in enumerate(cuts):
    assert s[0]==0 and s[-1]==verify.B0
    for x,y in zip(s,s[1:]):
        assert x<y
        for t in [x,y]:
            b=verify.fresh(plan,i,t,y-x,o[N])
            v=max(v,sum(u*f for u,f in zip(w,b)))
        N+=1
 assert len(o)==N
 return verify.up(v,verify.H),N
def verify2(obj,w):
 plan,cuts,o=obj;v=0
 assert len(cuts)==2 and sum(w)==10**12 and len(w)==86 and min(w)>=0
 bins=[]
 for i,G in enumerate(cuts):
    assert G[0]==0 and G[-1]==replay.T and G==sorted(set(G))
    bins.extend((i,l,r)for l,r in zip(G,G[1:]))
 assert len(o)==len(bins)
 for odds,(i,l,r)in zip(o,bins):
    for t in (r,l):
        J=replay.kernel(plan,i,l,r,t,odds)
        v=max(v,sum(a*b for a,b in zip(J,w)))
 return replay.ceildiv(v,replay.H),len(o)

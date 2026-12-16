"""Replay by whole-chunk Bernstein coefficients and a stars-and-bars price."""
from fractions import Fraction as F
from replay import log,H,direct,ceildiv
import json
def check(obj,p):
 (c,h,r,g,u),both=obj
 assert len(both)==2 and len(p)==86 and sum(p)==10**12 and all(v>=0 for v in p)
 assert 0<c<85 and 1<h<=1+c//2 and 0<r<1000 and g in range(1,1001) and u in range(1,1001)
 upper=lambda x:log(x.numerator,x.denominator)
 def times(x,q):return ceildiv(x*q.numerator,q.denominator)
 def ent(q):return times(upper(1/q),q)+times(upper(1/(1-q)),1-q)if q and q<1 else 0
 p=[F(x,10**12)for x in p]
 top=cnt=0
 for side,(nodes,op) in enumerate(both):
    R=F(r,1000) if not side else F(1000-r,1000)
    assert nodes==sorted(set(nodes)) and nodes[0]==0 and nodes[-1]==2**30 and len(op)+1==len(nodes)
    m=R*p[-1];q=p[-1]/86
    assert q<=m/(1+m)
    const=ent(q)+(times(ent(q/m),m) if m else 0)
    costs={}
    for a in range(c+1,86):
        if not p[a-1]:continue
        v=p[a-1]/a;colors=sum(2*h<=a and h<=j<=a-h for j in range(a+1))
        if colors:
            gamma=v/(v+colors)
            const+=colors*upper(1/(1-gamma))
            costs[a]=upper(1/gamma)
    for j,od in enumerate(op):
        x,y=[F(i,10**18)for i in od]
        assert 0<x<=1 and 0<y<=1
        low,high=[F(n,2**30)for n in nodes[j:j+2]];cnt+=1
        A,B=upper(1/x),upper(1/y)
        for s in (low,high):
            score=const+times(upper(1+x),R*s)+times(upper(1+y),1-R*s)
            def evaluate(k,n,a,t,d,tag):
                L,M,P,Q=direct(n,k,t.numerator,t.denominator)
                # Use the upper rounded prices throughout, then take the actual second differences.
                def w(i):return i*A if i<k else (a-i)*B+tag
                K=max([0]+[2*w(i)-w(i-1)-w(i+1)for i in range(1,n)])
                y=ceildiv(A*L+B*(M+(a-n)*P)+tag*P,Q)
                return y+times(K*n*(n-1),d**2/8)
            for a,t0 in enumerate(p[:-1],1):
                if not t0:continue
                if a<=c:
                    k=(g*a+999)//1000
                    v=evaluate(a+1-k if side else k,a,a,R*s,R*(high-low),0)
                else:
                    def single(t):
                        if t<h:return times(A,s*t)
                        if a-t<h:return evaluate(min(t,(a*u+999)//1000),t,a,s,high-low,0)
                        return evaluate((t*u+999)//1000,t,t,s,high-low,costs[a])
                    v=max(single(t)for t in range(a+1))
                score+=times(v,t0/a)
            top=max(top,score)
 return ceildiv(top*10**12,H),cnt

"""Verification by conditioned positions and a two-jump curvature bound."""
from verify import marks,H,up,log
import json
Q=10**12;D=1<<30;U=10**18
def check(obj,p):
 (C,h,r,g,l),sides=obj
 assert len(p)==86 and min(p)>=0 and sum(p)==Q and len(sides)==2
 assert 2<=C<=84 and 2<=h and 2*(h-1)<=C and 0<r<1000 and 0<min(g,l)<=max(g,l)<=1000
 maxi=0;N=0
 for d,(t,o) in enumerate(sides):
    R=r if d==0 else 1000-r
    assert t[0]==0 and t[-1]==D and len(o)==len(t)-1
    # charge the whole geometric series once for each type
    base=0;tags={}
    for a in range(C+1,86):
        u=a-2*h+1;q=p[a-1]
        if not u or not q:continue
        base+=u*log(q+a*Q*u,a*Q*u)
        tags[a]=log(q+a*Q*u,q)
    # full end support and mass cap for the tail
    b=p[-1];den=Q*86
    if b:
        assert b*(1000+R)<=Q*R*86
        base+=up(b*log(den,b)+(den-b)*log(den,den-b),den)
        base+=up(b*(1000*log(R*86,1000)+(R*86-1000)*log(R*86,R*86-1000)),den*1000)
    for (lo,hi),(x,y) in zip(zip(t,t[1:]),o):
        assert hi>lo and 0<min(x,y)<=max(x,y)<=U
        X,Y=log(U,x),log(U,y)
        N+=1
        for z in [lo,hi]:
            m=base+up(z*R*log(U+x,U)+(D*1000-z*R)*log(U+y,U),1000*D)
            def charge(a,i,k,rat,fee=0):
                hole,late,fire,total=marks(i,k,z*rat,D*1000)
                E=hole*X+(late+(a-i)*fire)*Y+fee*fire
                c=max(0,k*X+(a-k)*log(y,U)-fee+1 if k>1 else 0,(a-k+1)*Y+(k-1)*log(x,U)+fee if k<i else 0)
                # fee is an upper price; evaluate its polynomial exactly as a rounded constant.
                return up(E,total)+up(c*i*(i-1)*((hi-lo)*rat)**2,8*(D*1000)**2)
            for a,q in enumerate(p[:-1],1):
                if q==0:continue
                if a<=C:
                    k=up(a*g,1000)
                    w=charge(a,a,k if not d else a-k+1,R)
                else:
                    w=up((h-1)*z*X,D)
                    for i in range(h,a+1):
                        big=i>a-h
                        A=a if big else i
                        k=min(i,up(A*l,1000))
                        w=max(w,charge(A,i,k,1000,0 if big else tags[a]))
                m+=up(q*w,Q*a)
            maxi=max(maxi,m)
 return up(maxi*Q,H),N

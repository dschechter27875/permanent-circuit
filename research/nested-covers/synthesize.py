"""Optional numerical synthesis. Only submit self-generated, complete proposals to both exact checkers."""
import numpy as np, json, math, sys, time, lzma
from scipy.sparse import csr_matrix
from scipy.special import comb, betainc
from scipy.optimize import linprog
from scipy.optimize._highspy._core import _Highs
from functools import lru_cache
from basef import p,a,L,h
e=.5*(1-comb(a-1,(a-1)//2)/2.**(a-1))
def tangent(c,p):
 m=sum(p[c:])/2;q=sum(p[c:]/a[c:])
 t=max(1.e-13,e[:c]@p[:c]);b=min(m/(1+m),q);m+=1.e-13;b+=1.e-14
 return -np.log2((1-t)*(1-b))+np.r_[e[:c]*np.log2((1-t)/t),.5*np.log2(m/(m-b))+np.log2((m-b)*(1-b)/b**2)/a[c:]]
class Support:
 def __init__(self,C):
    h=self.h=_Highs()
    for k,v in [('output_flag',False),('solver','simplex'),('presolve','off'),('simplex_strategy',4),('primal_feasibility_tolerance',1.e-9),('dual_feasibility_tolerance',1.e-9)]:h.setOptionValue(k,v)
    self.i=ix=np.arange(172,dtype=np.int32)
    h.addCols(172,np.zeros(172),np.zeros(172),np.full(172,np.inf),0,[],[],[])
    h.addRow(1.,1.,172,ix,np.ones(172))
    nr=len(C)
    h.addRows(nr,np.zeros(nr),np.full(nr,np.inf),nr*172,np.arange(nr)*172,np.tile(ix,nr),C.ravel())
 def solve(self,v):
    self.h.changeColsCost(172,self.i,-v)
    self.h.run()
    sol=self.h.getSolution()
    return -self.h.getObjectiveValue(),np.array(sol.col_value),np.array(sol.row_dual[1:])
def norm(C):
    return C/np.maximum(abs(C).max(1),1.e-6)[:,None]
@lru_cache(None)
def flat(n):
 t=np.linspace(0,1,n+1)[:,None]
 A,K=np.array([(i,k) for i in a[:85]for k in range(1,i+1)]).T
 E=betainc(A-K+1,np.maximum(1,K-1),1-t);E[:,K==1]=0
 F=betainc(K,np.maximum(1,A-K),t);F[:,K==A]=0
 return t,E,F
def types():
 for c in range(1,86):
  yield (c,.5)
  if 5<=c<=35:
   for y in [.4,3/7,4/9,5/11,3/8,1/3]:
    if np.any(a[:c]*y%1<.999):yield c,y
  if c>=25 and (c%3==0 or c==85):
   for b in range(18,50,2):yield c,1/b
def getset(n):
 t,E,F=flat(n)
 catalogs=[];ix=[];seen=set()
 for c,y in types():
    k=np.maximum(1,np.ceil(a[:c]*y-1.e-10)).astype(int)
    if tuple(k)in seen:continue
    seen.add(tuple(k));catalogs.append((c,y))
    ix.append(np.r_[k-1+a[:c]*(a[:c]-1)//2,np.full(86-c,-1)])
 ix=np.array(ix)
 return catalogs,ix
def spot(p,n,pack):
 t,E,F=flat(n);t=t.ravel();s=np.minimum(t,1-t)
 items,ix=pack;C=np.array([c for c,y in items])
 pc=p*(ix>=0)
 d=(p-pc).sum(1);q=((p-pc)/a).sum(1)
 X=np.zeros((len(items),n+1));Z=X.copy()
 for j in range(85):
    if p[j]<1.e-14:continue
    X+=pc[:,j,None]*E.T[ix[:,j]]
    Z+=pc[:,j,None]*F.T[ix[:,j]]
 M=t*h(X)+(1-t)*h(Z)+L(d[:,None]*s,q[:,None]);ii=M.argmax(1);jj=np.arange(len(items))
 u=np.clip(X[jj,ii],1.e-9,1-1.e-9);v=np.clip(Z[jj,ii],1.e-9,1-1.e-9);l=t[ii];s=s[ii]
 m=np.maximum(1.e-10,d*s);b=np.minimum(m/(1+m),np.maximum(1.e-12,q))
 A=-l*np.log2(1-u)-(1-l)*np.log2(1-v)-np.log2(1-b)
 V=A[:,None]+np.where(ix>=0,(l*np.log2((1-u)/u))[:,None]*E[ii[:,None],ix]+((1-l)*np.log2((1-v)/v))[:,None]*F[ii[:,None],ix],(s*np.log2(m/(m-b)))[:,None]+(np.log2((m-b)*(1-b)/b**2))[:,None]/a)
 return V,M[jj,ii],l
def solve(C):
 r=linprog(np.r_[np.zeros(86),-1],A_ub=np.c_[-C,np.ones(len(C))],b_ub=np.zeros(len(C)),A_eq=[np.r_[np.ones(86),0]],b_eq=[1],bounds=[(0,None)]*86+[(None,None)],method='highs',options={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9})
 return -r.fun,r.x[:-1],-r.ineqlin.marginals
def spec(c,y):
 if isinstance(y,list):return np.array(y)
 return np.maximum(1,np.ceil(a[:c]*y-1.e-10)).astype(int)
def pq(p,c,y,t):
 A=a[:c];k=spec(c,y);T=t[:,None]
 E=betainc(A-k+1,np.maximum(1,k-1),1-T);E[:,k==1]=0
 F=betainc(k,np.maximum(1,A-k),T);F[:,k==A]=0
 return E*T,F*(1-T),E@p[:c],F@p[:c]
def fee(p,c,y,t):
 h=np.diff(t);mid=(t[:-1]+t[1:])/2;d=p[c:].sum();q=sum(p[c:]/a[c:]);s=np.minimum(mid,1-mid)
 _,_,u,v=pq(p,c,y,mid)
 u=np.clip(u,1.e-8,1-1.e-8);v=np.clip(v,1.e-8,1-1.e-8)
 m=np.maximum(1.e-10,d*s);b=np.minimum(m/(1+m),np.maximum(1.e-12,q))
 z=b/(m-b);w=b/(1-b)
 odds=np.c_[u/(1-u),v/(1-v),z,w]
 E,F,_,_=pq(p,c,y,t)
 A=a[:c];k=spec(c,y)
 l=np.log2((1-u)/u)[:,None];r=np.log2((1-v)/v)[:,None]
 jump=r*(A-k)-l*(k-1)
 curv=(A-1)*np.maximum(0,np.maximum((k>=2)*(l-jump),(k<A)*(r+jump)))
 rows=[]
 for sl in (slice(None,-1),slice(1,None)):
    T=t[sl]
    J=-T*np.log2(1-u)-(1-T)*np.log2(1-v)+np.log2(1+w)
    rows.append(J[:,None]+np.c_[E[sl]*l+F[sl]*r+curv*h[:,None]**2/8,(np.minimum(T,1-T)*np.log2(1+z))[:,None]-np.log2(z*w)[:,None]/a[c:]])
 return np.stack(rows,axis=1).reshape(-1,86),odds
def upgrade(C,U,c,y,t,P,D,lim=15,tol=.00003,detail=False):
 # A single vector of nonnegative price weights must work at both ends.
 F,o=fee(P,c,y,t);F=F.reshape(-1,172)-D
 C2=np.kron(np.eye(2),C);U=np.tile(U,2);q=len(C2)
 z=Support(C2);g=z.h;g.setOptionValue('simplex_strategy',1)
 g.changeColsCost(172,z.i,U)
 idx=q+1
 g.addRow(0,np.inf,172,z.i,F[0]);g.addCol(10.,0.,np.inf,1,[idx],[1.])
 oo=[];caps=[];WW=[];gap=-1e80;worst=0;count=0
 A=np.arange(idx+1,idx+lim+3,dtype=np.int32)
 for j,row in enumerate(F):
    if j:
        for i,r in enumerate(row):g.changeCoeff(idx,i,r)
    T=t[j:j+2]
    vals=[row];o1=[o[j]]
    best=1e5
    for l in range(lim+1):
        g.run()
        sol=g.getSolution()
        w=np.maximum(sol.row_dual[1:],0)
        b=w[:q]@C2+w[q:]@np.array(vals)
        m=(b-U).max()
        if m<best:best=m;X=w.copy();up=b.copy()
        if best<=max(tol,gap+1.e-7) or l==lim:break
        P1=np.maximum(sol.col_value[:-1],0)
        R,L=fee(P1.reshape(2,86).sum(0),c,y,T);J=R.ravel()-D
        if J@P1>=-1.e-8:break
        vals.append(J);o1.append(L[0])
        g.addRow(0,np.inf,172,z.i,J)
    if len(vals)>1:g.deleteRows(len(vals)-1,A[:len(vals)-1]);count+=len(vals)-1
    if best>gap:gap=best;worst=j
    caps.extend(up.reshape(2,86));WW.extend(X[:q].reshape(2,len(C)))
    oo.extend([[(w,o2) for w,o2 in zip(X[q:],o1)if w>1.e-12]]*2)
 if detail:print('pass',c,round(y,4),round(gap,8),'at',round(t[worst],6),'lp',count,'cells',len(F),flush=True)
 return np.max(caps,0),csr_matrix(np.array(WW)),oo,gap
def adapt(P,c,y,D,acc):
 t=np.arange(33)/32
 for i in range(15):
    F,o=fee(P,c,y,t);sc=(F@P).reshape(-1,2).max(1)
    h=np.diff(t)
    peak=sc.max()
    a1=a[:c];k=spec(c,y);l,r=-np.log2(o[:,:2].T)[:,:,None]
    jump=r*(a1-k)-l*(k-1)
    curv=(a1-1)*np.maximum(0,np.maximum((k>=2)*(l-jump),(k<a1)*(r+jump)))@P[:c]
    gap=np.maximum(peak-sc,0)
    add=(h*h*np.maximum(curv,0.5)/8>acc+gap*.052)
    if not np.any(add):break
    t=np.sort(np.r_[t,(t[:-1]+h/2)[add]])
 return t
from pathlib import Path
R=10**21;T=1<<30
def enc(z):return max(1,round(float(z)*R))
def odds(o):
 u,v,z,w=map(enc,o)
 return [u,v,z,min(R*R//z,w)]
def vec(W):return [[i,enc(x)]for i,x in enumerate(W)if x>1.e-18]

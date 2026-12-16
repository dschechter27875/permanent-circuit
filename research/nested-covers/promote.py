from init import *
from scipy.special import betainc
from functools import lru_cache
T=1<<30
def ranks(aa,g):return (aa*g+999)//1000
def build(plan,i,s):
 c,h,r,f,g,ka=plan
 R=(r if not i else 1000-r)/1000
 A=a[:c];K=ranks(A,g)
 if i:K=A-K+1
 t=s*R
 A=np.r_[A,np.tile(a[c:85],h-1)];j=np.r_[np.zeros(c,dtype=int),np.repeat(np.arange(1,h),85-c)]
 n=A-j
 k=np.r_[K,np.minimum(ranks(A[c:],ka),n[c:])]
 P=np.where((j==0)[None,:],t[:,None],s[:,None])
 x=betainc(n-k+1,k-1,1-P);x[:,k==1]=0
 y=betainc(k,n-k,P);y[:,k==n]=0
 holes=P*n*x
 marks=(1-P)*n*y
 marks[:,c:]+=j[c:]*betainc(k[c:],n[c:]-k[c:]+1,P[:,c:])
 return holes,marks,A,k,n
def terms(plan,i,s,pr,low=.105,tune=1):
 c,h,r,f,g,ka=plan
 R=(r if not i else 1000-r)/1000;F=np.reshape(np.array(f,dtype=float)/1000,(1,-1,1))
 t=s*R
 q=max(1e-9,pr[c:]@(1/a[c:]));d=max(1e-8,pr[c:].sum())
 U,Y,A,k,n=build(plan,i,s)
 u=((U[:,:c]@(pr[:c]/a[:c]))/np.maximum(t,1e-40)).clip(low,.4999)
 v=((Y[:,:c]@(pr[:c]/a[:c]))/(1-t)).clip(low,.4999)
 X=np.log2(1/u-1);Z=np.log2(1/v-1)
 # optimize the deficit price at the current span
 H1=U*X[:,None]+Y*Z[:,None]
 O=H1[:,c:].reshape(len(t),h-1,85-c)
 j=np.arange(1,h)[None,:,None]
 A0=a[c:85]-j
 L0=(X*s)[:,None,None]*j
 best=np.full(len(t),1e8)
 param=np.zeros((len(t),3))
 def ev(V,B):
    z=np.exp2(-V);y=np.exp2(V-B)
    K=sum(y**i for i in range(h))+z/(1-z)
    W=np.maximum(0,np.log2(K*(1-q)/q)-V*h)
    J=np.log2(1+np.exp2(-W-h*V)*K)+q*W+d*R*(s*V+(1-s)*B)
    A1=W[:,None,None];A2=(s*V+(1-s)*B)[:,None,None]
    extra=np.maximum((O-A1-A2*A0)*F,(L0-A1-A2*j)*F+(1-F)*(h-j)*B[:,None,None])
    m=J+np.maximum(0,extra.max(1))@(pr[c:85]/a[c:85])+(h-1)*B*pr[85]/86
    ix=m<best
    param[ix]=np.stack([W,V,B],1)[ix];best[ix]=m[ix]
    return m
 ell=max(.001,d*R/q-h)
 ell=(ell-1+np.sqrt((ell-1)**2+4*h*ell))/2
 Vbase=min(1.,max(.002,np.log2(1+1/ell)))
 for factor in ([1.,.77,1.25] if tune else [1.]):
    V=Vbase*factor*np.ones_like(s)
    lo=0*s;hi=np.minimum(10*V,4.)
    for _ in range(16 if tune else 9):
        l=(lo*2+hi)/3;r=(hi*2+lo)/3
        mask=ev(V,l)<ev(V,r)
        hi=np.where(mask,r,hi);lo=np.where(mask,lo,l)
    ev(V,lo*0)
 return np.c_[u/(1-u),v/(1-v),np.exp2(-param)]
def endpoints(plan,i,s,width,od):
 c,h,r,f,g,ka=plan;R=(r if not i else 1000-r)/1000;F=np.reshape(np.array(f,dtype=float)/1000,(1,-1,1))
 t=s*R
 x,y,w,z,b=od.T
 X,Y,W,V,B=-np.log2(od.T)
 J=np.log2(1+w*(sum(z**j*b**(h-j) for j in range(1,h))+z**h/(1-z)))+t*np.log2(1+x)+(1-t)*np.log2(1+y)
 U,L,A,k,n=build(plan,i,s)
 jump=(A-k)*Y[:,None]-(k-1)*X[:,None]
 curv=n*(n-1)*np.maximum(0,np.maximum((k>=2)*(X[:,None]-jump),(k<n)*(Y[:,None]+jump)))
 err=U*X[:,None]+L*Y[:,None]+curv*np.where(A==n,R*R,1)*width[:,None]**2/8
 ans=np.zeros((len(s),86))
 ans[:,:c]=err[:,:c]/a[:c]
 j=np.arange(1,h)[None,:,None];n=a[c:85]-j
 vv=V*s+(1-s)*B
 O=err[:,c:].reshape(len(t),h-1,85-c)
 E1=F*(O-W[:,None,None]-vv[:,None,None]*n)
 E2=F*((s*X-vv)[:,None,None]*j-W[:,None,None])+(1-F)*B[:,None,None]*(h-j)
 ans[:,c:85]=np.maximum(0,np.maximum(E1,E2).max(1))
 ans[:,85]=(h-1)*B
 ans[:,c:]=(ans[:,c:]+W[:,None])/a[c:]+R*vv[:,None]
 return ans+J[:,None]
def cell(plan,i,s,pr,low=.105,tune=1):
 m=(s[:-1]+s[1:])/2;w=np.diff(s)
 od=terms(plan,i,m,pr,low,tune)
 F=endpoints(plan,i,np.stack([s[:-1],s[1:]],axis=1).ravel(),w.repeat(2),od.repeat(2,0))
 return F,od
def adapt(plan,i,pr,acc=.00003,low=.105):
 s=np.arange(33)/32
 for it in range(14):
    mid=(s[:-1]+s[1:])/2
    F,O=cell(plan,i,s,pr,low,int(it>=2))
    z=(F@pr).reshape(-1,2).max(1)
    vals=endpoints(plan,i,mid,mid*0,O)@pr
    target=max(vals)
    add=((z>target+acc)&(z>vals+acc))|((np.diff(s)>1/128)&(mid>0.45))
    if not add.any():
        if it>=2:return s,F,O
        continue
    s=np.sort(np.r_[s,mid[add]])
 return s,*cell(plan,i,s,pr,low)
def get(plan,pr,acc=.000025,low=.105):
    left,right=[adapt(plan,i,pr,acc,low)for i in (0,1)]
    return [left[0],right[0]],np.concatenate([left[1],right[1]]),np.concatenate([left[2],right[2]])
def scan(plan,pr,n=44,low=.105):
    z=[]
    for i in (0,1):
        s=np.r_[np.arange(.09,.7,.075),np.linspace(.7,1,n)]
        O=terms(plan,i,s,pr,low,0)
        z.append((endpoints(plan,i,s,s*0,O)@pr).max())
    return max(z)
if __name__=='__main__':
 for c,h in [(10,4),(12,5),(13,5),(15,6)]:
    plan=[c,h,481,225,500,470]
    t,F,O=get(plan,p,acc=3e-5,low=.105)
    print(plan,[len(x)for x in t],max(F@p),scan(plan,p),flush=True)

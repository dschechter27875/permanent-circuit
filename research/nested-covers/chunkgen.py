"""Fixed cut, typed diagonal chunks, deferred pooled tail."""
from chunk import *
import sys
def obj(pl,v,i,s,width,od):
 c,h,r,g,ka=pl;R=(r if not i else 1000-r)/1000;t=s*R
 x,y=od.T;X,Y=-np.log2(od.T)
 K=t*np.log2(1+x)+(1-t)*np.log2(1+y)+L(R*v[-1],v[-1]/86)
 def B(A,I,k,p,w,fee):
    E,M,Z=probs(A,I,k,p)
    jump=(A-k)*Y[:,None]-(k-1)*X[:,None]+fee
    cur=I*(I-1)*np.maximum.reduce([np.zeros_like(jump),(k>=2)*(X[:,None]-jump),(k<I)*(Y[:,None]+jump)])
    return E*X[:,None]+M*Y[:,None]+Z*fee+cur*w*w/8
 A=a[:c];k=(A*g+999)//1000
 K+=B(A,A,A+1-k if i else k,t[:,None],R*width[:,None],0.)@(v[:c]/A)
 for aa in np.where(v[c:85]>0)[0]+1+c:
    q=v[aa-1]/aa;u=aa-2*h+1
    if u:
        K+=u*np.log2(1+q/u)
    I=np.arange(h,aa+1)
    masks=np.where(I>aa-h,aa,I)
    fee=(I<=aa-h)*np.log2(1+u/q)
    k=np.minimum((masks*ka+999)//1000,I)
    vals=B(masks,I,k,s[:,None],width[:,None],fee)
    K+=q*np.maximum(vals.max(1),s*X*(h-1))
 return K
def cell(pl,v,i,s):
 c,h,r,g,ka=pl;R=(r if not i else 1000-r)/1000
 mid=(s[1:]+s[:-1])*.5
 t=mid[:,None]*R;A=a[:c];k=(A*g+999)//1000
 E,M,_=probs(A,A,A+1-k if i else k,t)
 T=t.ravel()
 u=(E@(v[:c]/A))/T;d=(M@(v[:c]/A))/(1-T)
 vv=sum(v[c:85]);arr=[]
 for b0,b1 in [(.0,.0),(.1,.1),(.25,.25),(.35,.25),(.05,.25),(.25,.5),(.5,.5),(.25,.75),(.5,1.),(1.,1.)]:
    l=(u+b0*vv*(1-mid)).clip(.001,.5)
    r=(d+b1*vv*(1-mid)*R/(1-T)).clip(.001,.5)
    xy=np.column_stack((l/(1-l),r/(1-r)))
    arr.append((obj(pl,v,i,mid,0*mid,xy),xy))
 O=np.array([y for _,y in arr])[np.argmin([z for z,_ in arr],axis=0),np.arange(len(mid))]
 return obj(pl,v,i,np.stack([s[:-1],s[1:]],axis=1).ravel(),np.diff(s).repeat(2),O.repeat(2,axis=0)).reshape(-1,2).max(1),O
def propose(pl,v):
 K=0;L=[]
 for i in [0,1]:
    s=np.arange(65)/64
    for rep in range(5):
        z,o=cell(pl,v,i,s)
        if rep==4:break
        k=z>max(z)-(.006/(2**rep))
        s=np.sort(np.r_[s,((s[:-1]+s[1:])/2)[k]])
    L.append([[int(t*2**30) for t in s],[[min(10**18,round(float(x)*1e18))for x in row]for row in o]])
    K=max(K,z.max())
 return K,[pl,L]
if __name__=='__main__':
 for i,pr in enumerate(profiles):
    plans=[]
    for c,h in [(15,5),(23,7),(30,10),(36,13),(45,14),(50,15),(60,19),(75,20)]:
        for r in [470,480,490,500]:
            for g in [460,500]:
                pl=[c,h,r,g,470]
                v=max(cell(pl,pr,i,np.arange(65)/64)[0].max() for i in [0,1])
                plans.append((v,pl))
    res=[propose(pl,pr)for _,pl in sorted(plans)[:3]]
    k,cert=min(res)
    print(i,k,cert[0],[len(r[0])-1 for r in cert[1]],flush=True)
    json.dump(cert,open('diag%d.json'%i,'w'))

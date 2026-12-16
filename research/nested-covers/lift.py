"""Revalue only stored inequalities. No generation of additional two-region orders or prices."""
from synthesize import *
from promote import endpoints
import pickle
def oldcharge(data,c):
 w,rat=data
 base=-np.log2(np.array(w,float)*1e-24)
 k=len(w)-1
 v=-np.log2(rat*1e-24)
 f=np.log2(sum(w[:-1])*1e-24+w[-1]*1e-24/(1-rat*1e-24))
 costs=np.r_[base,base[-1]+np.arange(1,171-k)*v]
 Z=np.array([np.max(costs[:i+1]+costs[i::-1])/(2*i) for i in range(1,171)])
 return f+np.r_[np.zeros(c),Z[c:85],Z[85:].max()]+1e-12
def rows(b):
 _,c,y,t,L,O,cap,*extra=b
 x=[];y1=[];mass=[];li=[]
 if b[0]=='promote':
    blocks=[]
    for j0,cut in enumerate(t):
        for l,r in zip(cut,cut[1:]):
            blocks.append((j0,l,r))
 for j in range(0,len(O),2):
    for z,o in O[j]:
        if b[0]=='promote':
            i,l,r=blocks[j//2];x.append(l);y1.append(r)
        else:x.append(t[j//2]);y1.append(t[j//2+1])
        mass.append(z);li.append(j)
 if not x:return [],[],None
 i0=np.array(li);P=np.array([o for j in range(0,len(O),2)for z,o in O[j]])
 a0=a[:c];k=spec(c,y)if b[0]!='promote'else None
 lo,hi=-np.log2(P[:,:2]).T;U=[]
 if b[0]=='promote':
    id0=np.array([blocks[j//2][0] for j in li])
    for tt in map(np.array,[x,y1]):
        V=np.zeros((len(tt),86))
        for side in [0,1]:
            ix=id0==side
            V[ix]=endpoints(y,side,tt[ix],np.subtract(y1,x)[ix],P[ix])
        U.append(V)
    return i0,np.array(mass),np.stack(U,axis=1)
 jump=hi[:,None]*(a0-k)-lo[:,None]*(k-1)
 cur=(a0-1)*np.maximum(0,np.maximum((k>=2)*(lo[:,None]-jump),(k<a0)*(hi[:,None]+jump)))*(np.subtract(y1,x)[:,None]**2/8)
 for T0 in map(np.array,[x,y1]):
    e,f,_,_=pq(p,c,y,T0)
    J=T0*np.log2(1+P[:,0])+(1-T0)*np.log2(1+P[:,1])
    V=J[:,None]+np.zeros((len(J),86))
    V[:,:c]+=cur+e*lo[:,None]+f*hi[:,None]
    if extra:V+=oldcharge(extra[0],c)
    else:
        V+=np.log2(1+P[:,3:4])
        V[:,c:]+=(np.minimum(T0,1-T0)*np.log2(1+P[:,2]))[:,None]-np.log2(P[:,2:3]*P[:,3:4])/a[c:]
    U.append(V)
 return i0,np.array(mass),np.stack(U,axis=1)
def recast(D,src,tag):
 _,_,S,C,w,P=pickle.load(open(src+'.bin','rb'));Z=[];C=[]
 for b in S:
    if b[0]=='literal':
        import verify
        v=np.array(verify.simple(*b[1][1:]),float)/verify.H-D
    elif b[0]=='simple':v=tangent(*b[1:])-D
    else:
        i0,mass,J=rows(b);U=b[4]@np.array(C)
        if len(i0):
            for i in range(2):np.add.at(U,i0+i,mass[:,None]*(J[:,i]-D))
        v=U.max(0)+2e-10;b=(*b[:6],v,*b[7:])
    C.append(norm(v[None,:])[0]);Z.append(b)
 C=np.array(C);v,P,w=solve(C)
 print(tag,v,len(Z),flush=True);pickle.dump((D,[],Z,C,w,P),open(tag+'.bin','wb'))
if __name__=='__main__':
 for tag in sys.argv[2:]:recast(float(tag)/1e6,sys.argv[1],'z'+tag)

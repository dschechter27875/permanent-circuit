import nested
from lift import *
import cover,verify
def rev(D,src,tag):
 _,_,S,C,w,P=pickle.load(open(src+'.bin','rb'));Z=[];C=[]
 for b in S:
    if b[0]=='simple':v=tangent(*b[1:])-D
    elif b[0]=='literal':v=np.array(verify.simple(*b[1][1:]),float)/verify.H-D
    elif b[0]=='pack':
        u=b[2][0]/1.e12
        y=nested.proposal(u,D)
        G=cover.planes(y)
        U=b[4]@np.array(C)+b[5][:,None]*G
        v=U.max(0)+2e-9;b=(b[0],b[1],y,None,b[4],b[5],v)
    else:
        i0,mass,J=rows(b);U=b[4]@np.array(C)
        if len(i0):
            for i in range(2):np.add.at(U,i0+i,mass[:,None]*(J[:,i]-D))
        v=U.max(0)+2e-10;b=(*b[:6],v,*b[7:])
    C.append(norm(v[None,:])[0]);Z.append(b)
 C=np.array(C);v,P,w=solve(C)
 print(tag,v,len(Z),flush=True);pickle.dump((D,[],Z,C,w,P),open(tag+'.bin','wb'))
if __name__=='__main__':
 for tag in sys.argv[2:]:rev(float(tag)/1e6,sys.argv[1],'q'+tag)

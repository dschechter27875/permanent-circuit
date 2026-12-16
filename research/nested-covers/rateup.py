"""Use a stronger bank at a weaker goal, preserving precise conditions per branch."""
from cover import *
from nested import proposal
import verify,rapid,root
def grow(tag,src,D):
 d,_,old,AC,w,P=pickle.load(open(src+'.bin','rb'));assert d<D
 # Rebuild H with a safe normalization link. Keep each old cap, using its original scale.
 C=[];S=[]
 for i,b in enumerate(old):
    if b[0]=='simple':
        v=tangent(*b[1:])-D;S.append(b);C.append(v/max(1e-6,max(abs(v+(D-d)))))
    elif b[0]=='literal':
        v=np.array(verify.simple(*b[1][1:]),float)/verify.H-D;S.append(b);C.append(v/max(1e-6,max(abs(v+(D-d)))))
    else:
        L=b[4]
        T=L@(np.array(C)-AC[:i])
        if b[0]=='pack':
            y=proposal(b[2][0]*1e-12,D)
            T+=(planes(y)-planes(b[2]))*b[5][:,None]
        else:
            y=b[2]
            T-=np.array([sum(v for v,o in item)for item in b[5]])[:,None]*(D-d)
        v=b[6]+np.max(T,0)+1.e-11
        # Changing normalization would lose dominance in older necessary rows. Rescale future links to restore old units.
        orig=max(max(abs(b[6])),1e-6);f=max(max(abs(v)),1e-6)
        S.append((b[0],b[1],y,b[3],L,b[5],v,*b[7:]))
        C.append(v/orig)
 # weights matching actual solver scales
 normfac=np.maximum(np.max(abs(np.array(C)),1),1e-6)
 for j,b in enumerate(S):
    if b[0] in ('simple','literal'):continue
    L=b[4].multiply(normfac[:j]).tocsr()
    S[j]=(*b[:4],L,*b[5:])
 save(tag,S,norm(np.array(C)),D)
if __name__=='__main__':grow(sys.argv[1],sys.argv[2],float(sys.argv[3])/1e6)

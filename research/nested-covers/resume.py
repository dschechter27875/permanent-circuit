"""Read only a public JSON witness. This restores the schedule menu, not the original LP basis."""
from synthesize import *
import verify,pickle
def readmenu(filename,out):
 d,book,mix=json.load(lzma.open(filename));D=d/1e9
 S=[];C=[]
 for j,item in enumerate(book):
    typ=item[0]
    if typ=='H':
        S.append(('literal',item))
        v=np.array(verify.simple(*item[1:]),float)/verify.H-D
        C.append(norm(v[None,:])[0]);continue
    if typ=='A':
        _,y,rows,div,b=item
        inds=[(k,i,v/R) for k,(links,coef) in enumerate(rows) for i,v in links]
        if inds:
            x,z,t=zip(*inds);mat=csr_matrix((t,(x,z)),shape=(86,j))
        else:mat=csr_matrix((86,j))
        m=np.array([q/R for links,q in rows])
        b=np.array(b,dtype=float)/R
        S.append(('pack',0,y,None,mat,m,b))
        C.append(b*(R/div));continue
    _,y,ts,rows,div,b,*extra=item
    c=y[0] if typ=='P' else len(y)
    ts=[np.array(t)/T for t in ts]if typ=='P'else np.array(ts)/T
    loc=[(k,i,v/R)for k,(links,odds0) in enumerate(rows)for i,v in links]
    if loc:
        x,z,t=zip(*loc)
        mat=csr_matrix((t,(x,z)),shape=(len(rows),j))
    else:mat=csr_matrix((len(rows),j))
    O=[[(v/R,np.array(o,dtype=float)/R)for v,o in z]for l,z in rows]
    b=np.array(b,dtype=float)/R
    S.append(('promote' if typ=='P'else 'rank',c,y,ts,mat,O,b,*extra))
    C.append(b*(R/div))
 C=np.array(C);v,P,w=solve(C)
 pickle.dump((D,[],S,C,w,P),open(out+'.bin','wb'))
 print('Recovered',len(S),'proposals at',d,'per billion')
if __name__=='__main__':readmenu(*sys.argv[1:])

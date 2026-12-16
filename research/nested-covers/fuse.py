"""Unite two banks that share a common prefix. Redo the separation LP."""
import numpy as np,pickle,sys
from scipy.sparse import hstack,csr_matrix
from cover import save
def join(name,prefix,left,right):
    D,_,Z,G,_,_=pickle.load(open(prefix+'.bin','rb'))
    k=len(Z)
    A,_,S,C,_,_=pickle.load(open(left+'.bin','rb'))
    B,_,V,F,_,_=pickle.load(open(right+'.bin','rb'))
    assert D==A==B and np.array_equal(C[:k],G)and np.array_equal(F[:k],G)
    off=len(S)-k
    for item in V[k:]:
        m=item[4]
        m=hstack([m[:,:k],csr_matrix((m.shape[0],off)),m[:,k:]],format='csr')
        S.append((*item[:4],m,*item[5:]))
    save(name,S,np.vstack([C,F[k:]]),D)
if __name__=='__main__':join(*sys.argv[1:])

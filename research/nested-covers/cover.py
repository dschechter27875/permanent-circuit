from synthesize import *
from packrows import rows as gp

from scipy.optimize._highspy._core import _Highs
import pickle
SCALE=10**12
def planes(v):
 u,q=np.array(v[:2])/SCALE
 return gp(u,q)
# Every possible failure has one branch; a nonnegative linear-combination cap for each branch
def cap(C,G,U,eps=2e-9):
 g=_Highs()
 for k,v in [('output_flag',False),('presolve','off'),('simplex_strategy',1),('primal_feasibility_tolerance',1.e-9),('dual_feasibility_tolerance',1.e-9)]:g.setOptionValue(k,v)
 I=np.arange(86,dtype=np.int32)
 g.addCols(86,U,np.zeros(86),np.full(86,np.inf),0,[],[],[])
 g.addRow(1.,1.,86,I,np.ones(86))
 q=len(C);g.addRows(q,np.zeros(q),np.full(q,np.inf),86*q,np.arange(q)*86,np.tile(I,q),C.ravel())
 # bounded violation column for infeasible branches
 g.addRow(0.,np.inf,86,I,G[0]);g.addCol(6.,0.,np.inf,1,[q+1],[1.])
 weights=[];bounds=[];base=None
 for j,row in enumerate(G):
    if j:
        for k,v in enumerate(row):
            if v!=G[j-1,k]:g.changeCoeff(q+1,k,v)
    g.run()
    if int(g.getModelStatus())!=7:raise ValueError(g.getModelStatus())
    w=np.maximum(0,g.getSolution().row_dual[1:]);vec=w[:q]@C+w[q]*row
    weights.append(w);bounds.append(vec)
 return np.max(bounds,axis=0)+eps,csr_matrix(np.array(weights))
def save(tag,S,C,D):
 z,P,w=solve(C)
 pickle.dump((D,[],S,C,w,P),open(tag+'.bin','wb'))
 print('save',len(C),tag,z,flush=True)

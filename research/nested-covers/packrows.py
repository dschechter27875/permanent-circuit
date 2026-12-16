from init import *
from synthesize import solve,linprog,norm
def rows(u,q):
 A=np.maximum.outer(a[:85],a)
 return np.vstack([1./A-(u/a[:85]+q)[:,None],np.r_[np.full(85,u-1),u]])

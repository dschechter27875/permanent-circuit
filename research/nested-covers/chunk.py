from init import *
from scipy.special import betainc
V=[[i/1e12 for i in r[1]] for r in json.load(open('extra.json'))]
profiles=[p,*map(np.array,V)]
def probs(a,i,k,s):
 x=i*s*betainc(i-k+1,np.maximum(1,k-1),1-s)*(k>1)
 y=i*(1-s)*betainc(k,np.maximum(1,i-k),s)*(k<i)
 z=betainc(k,i-k+1,s)
 return x,y+(a-i)*z,z

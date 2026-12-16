import numpy as np,json
from scipy.special import comb,entr
p=np.array(json.load(open('plusw93896.json'))[0]['p'])/1e12
a=np.arange(1,87);H=lambda z:(entr(np.clip(z,0,1))+entr(np.clip(1-z,0,1)))/np.log(2)
def L(m,q):
 b=np.minimum(m/(1+m),q)
 return H(b)+m*H(b/np.maximum(1e-90,m))

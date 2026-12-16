import json, numpy as np,math
from scipy.special import entr,comb
from pathlib import Path
p=np.array(json.load(open(Path(__file__).parent/'new.json')))*1e-12
a=np.arange(1,87)
def h(x):return (entr(np.maximum(x,0))+entr(np.maximum(1-x,0)))/math.log(2)
def L(m,q):
 b=np.minimum(q,m/(1+m));return h(b)+m*h(b/np.maximum(m,1e-90))

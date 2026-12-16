from localpack import *
def search(w):
 import nested as n
 from scipy.optimize import minimize_scalar
 import numpy as np
 def cost(u):return n.rate(u,qexact(w,round(u*K))[0]/K)
 z=minimize_scalar(cost,bounds=(.01,min(.4,sum(w[:-1])/K)),method='bounded',options={'xatol':1e-11})
 U=round(z.x*K)
 options=[U]+[sum(w[:i])for i in range(1,15)if 0<sum(w[:i])<.4*K]
 return min(([u,qexact(w,u)[0]]for u in options),key=lambda v:val(w,v))
if __name__=='__main__':
 if 'generate' in sys.argv:
    json.dump([search(w)for w in examples],open('nested.json','w'))
 data=json.load(open('nested.json'))
 assert len(data)==len(examples)
 for i,(v,w) in enumerate(zip(data,examples)):
    print(i,val(w,v),v,flush=True)

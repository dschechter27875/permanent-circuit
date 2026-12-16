import cover,sys
from functools import lru_cache
from init import *
from scipy.optimize import brentq
def E(u,y):return (u+y)*H(y/(u+y))
# E(u,m)-L(m,q) exact interior extremum at qm/(m-q)=u
def rate(u,q,y=None):
 d=1-u
 if y is None:y=d*.5
 # derivative of L-E in capped range is positive for u<=q, otherwise vanishes at m=uq/(u-q)
 peak=y if u<=q else min(y,u*q/(u-q))
 return H(u)+max(0,L(peak,q)-E(u,peak),L(d-y,q)-E(u,y))
def best(u,q):
 # y > d/2 allows improvement? left has maximum at y* if earlier peak, otherwise increases
 return rate(u,q)
def solve(u,D):
 return brentq(lambda q:rate(u,q)-D,1.e-9,.6)
K=10**12
@lru_cache(None)
def proposal(u,D):
 return [round(u*K),int(solve(u,D-2.e-7)*K)]
def menu(D):
 return [proposal(u,D)for u in [.14,.144,.146,.148,.142,.138,.135,.13,.15,.16,.17,.175,.18,.19,.20,.21,.22,.24,.115,.1,.08]]
cover.plane_set=menu

import sys
from rateup import grow
import pickle,numpy as np
def test(name,D):
 tag='rev'+str(D)
 grow(tag,name,D/1e6)
 _,_,S,C,w,P=pickle.load(open(tag+'.bin','rb'))
 return (w@C).max()
if __name__=='__main__':
 name=sys.argv[1]
 lo,hi=map(int,sys.argv[2:4])
 while hi-lo>1:
    mid=(hi+lo)//2
    if test(name,mid)<-2e-7:hi=mid
    else:lo=mid
 if test(name,hi)<-2e-7:print('WIN',hi)

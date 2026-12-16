from nlocal import *
from nested import *
from cover import *
def test(src):
 D,_,S,C,w,P=pickle.load(open(src+'.bin','rb'))
 probes=[proposal(x,D)for x in np.arange(.108,.18,.0005)]
 G=np.array([planes(v)for v in probes])
 packs=getset(150)
 cases=[]
 for i in [3,4,5]:
    g=G[0][i]
    r=linprog(-g,A_ub=-C,b_ub=np.zeros(len(C)),A_eq=np.ones((1,86)),b_eq=[1],bounds=(0,None),options={'primal_feasibility_tolerance':1.e-9,'dual_feasibility_tolerance':1.e-9})
    p=r.x
    f=(G[:,i]@p)
    v,m,records=spot(p,150,packs)
    cases.append(p)
    print('branch',i+1,'price',f.min(),f.argmin(),'min',m.min(),'count',sum(m<D),'mass',p[:i+1].sum(), 'prev',p[:i].sum(),'profile',[(j+1,round(float(x),3))for j,x in enumerate(p)if x>.03],flush=True)
 np.save(src+'b.npy',np.array(cases))
if __name__=='__main__':test(sys.argv[1])

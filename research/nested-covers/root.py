from dn import *
import rapid
def broad(tag,seed,limit):
 D,_,S,C,w,P=pickle.load(open(seed+'.bin','rb'))
 packs=getset(200)
 jobs=[multi.proposal(u,D) for u in np.arange(.095,.1905,.0005)]
 bank=np.stack([planes(v)for v in jobs])
 def add(v):
    nonlocal C
    S.append(v);C=np.vstack([C,norm(v[6][None,:])])
 def ext(j):
    g=bank[0,j]
    r=linprog(-g,A_ub=-C,b_ub=np.zeros(len(C)),A_eq=np.ones((1,86)),b_eq=[1],bounds=(0,None),options={'primal_feasibility_tolerance':1.e-9,'dual_feasibility_tolerance':1.e-9})
    if not r.success:raise ValueError(r.message)
    return r.x,-r.ineqlin.marginals
 def choose(full):
    Z,W=zip(*[ext(i)for i in range(86 if full else 8)])
    H=np.array(W)@C
    v=H.max(1)+bank[:,:len(W),0]
    # each branch changes by a constant, except pooled exception
    v=(H+bank[0,:len(W)]).max(1)+(bank[:,:len(W),0]-bank[0,:len(W),0])
    j=v.max(1).argmin()
    return j,v[j],Z,np.array(W)
 for it in range(int(limit)):
    z,P,w=solve(C)
    if z<-1.e-8:print('WIN');break
    j,val,X,W=choose(False)
    if max(val)<-1.e-7:
        j,val,X,W=choose(True)
        if max(val)<-1.e-7:
            b=(W@C+bank[j]).max(0)+3.e-9
            add(('pack',0,jobs[j],None,csr_matrix(W),np.ones(86),b));print('WIN');break
    print('height',len(S),float(max(val)),val.argmax()+1,jobs[j],flush=True)
    for a in val.argsort()[::-1]:
        if val[a]<-1.e-7:continue
        item=step(C,X[a],packs,D,-bank[j,a],lim=5)
        if item is not None:
            add(item);break
    else:print('STUCK');break
    if it%8==0:save(tag,S,C,D)
 save(tag,S,C,D)
if __name__=='__main__':broad(*sys.argv[1:])

import nested as multi
from cover import *
from scipy.sparse import block_diag,hstack,vstack,eye
def hull(C,G,P):
    _,wa=cap(C,G,np.zeros(86));ww=wa.toarray();h=ww[:,:-1]@C+ww[:,-1:]*G
    js=np.where(h.max(1)>-1.e-6)[0]
    if not len(js): return h.max(0)+1e-9,wa
    M=hstack([-vstack([eye(86)]*len(js)),block_diag([np.vstack([C,G[i]]).T for i in js])]).tocsr()
    r=linprog(np.r_[P,np.zeros(M.shape[1]-86)],A_ub=M,b_ub=np.zeros(M.shape[0]),bounds=[(-1,1)]*86+[(0,500)]*(M.shape[1]-86),method='highs',options={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9})
    if not r.success or r.fun>-1.e-6:return None,None
    ww*=np.maximum(1,1.01/np.maximum(1.e-6,-h.max(1)))[:,None]
    ww[js]=np.maximum(0,r.x[86:].reshape(len(js),-1))
    A=ww[:,:-1]@C+ww[:,-1:]*G
    M=A.max(0)+1.e-8
    return M,csr_matrix(ww)
def push(tag,seed,lim=25):
 D,_,S,C,w,P=pickle.load(open(seed+'.bin','rb'))
 cases=multi.menu(D)
 for i in range(lim):
    z,P,w=solve(C)
    print('PEAK',len(S),z,flush=True)
    if z<-1.e-8:print('WIN');break
    cand=sorted([(max(G@P),j,G) for j,v in enumerate(cases)for G in [planes(v)]])
    for v,j,G in cand:
        if v>=-1.e-6:continue
        b,W=hull(C,G,P)
        if b is None or b@P>=-1.e-6:continue
        print('COVER',cases[j][0],v,b@P,abs(W).max(),flush=True)
        S.append(('pack',0,cases[j],None,W[:,:-1],W[:,-1].toarray().ravel(),b));C=np.vstack((C,norm(b[None,:])))
        break
    else:print('STALL',cand[0][0]);break
 save(tag,S,C,D)
if __name__=='__main__':push(*sys.argv[1:])

"""Combination of retained certificate rows. All old price data stay fixed."""
from lift import *
import rapid
def tighten(D,C,b):
    target=b[6];c=b[1];O=b[5]
    i0,mass,F=rows(b)
    C2=np.kron(np.eye(2),C);q=len(C2);U=np.tile(target,2)
    g=Support(C2);g=g.h;g.setOptionValue('simplex_strategy',1)
    I=np.arange(172,dtype=np.int32)
    g.changeColsCost(172,I,U)
    idx=q+1
    weights=[];new=[];cap=np.full(86,-10000.)
    if len(i0):F=F.reshape(-1,172)-D
    cnt=[0]*len(O)
    for j in i0:cnt[j]+=1
    off=0
    g.addRow(0,np.inf,172,I,np.zeros(172));g.addCol(10.,0.,np.inf,1,[idx],[1.])
    for i in range(0,len(O),2):
        n=cnt[i]
        if n:
            x=F[off:off+n]
            for j,r in enumerate(x[0]):g.changeCoeff(idx,j,r)
            for row in x[1:]:g.addRow(0,np.inf,172,I,row)
        else:
            for j in range(172):g.changeCoeff(idx,j,0.)
        g.run();s=g.getSolution()
        w=np.maximum(0,s.row_dual[1:])
        z=w[:q]@C2
        if n:z+=w[q:]@x
        if n>1:g.deleteRows(n-1,np.arange(idx+1,idx+n,dtype=np.int32))
        cap=np.maximum(cap,z.reshape(2,86).max(0))
        new.extend([[(y,it[1])for y,it in zip(w[q:],O[i])if y>1e-15]]*2)
        weights.extend(w[:q].reshape(2,len(C)))
        off+=n
    return (*b[:4],csr_matrix(np.array(weights)),new,cap+3e-10,*b[7:])
def fit(src,base,tag):
 d,_,old,_,_,_=pickle.load(open(src+'.bin','rb'))
 D,_,S,C,w,pr=pickle.load(open(base+'.bin','rb'))
 if len(S)>200:print('cost',len(S))
 t0=time.time()
 for i,item in enumerate(old[:61]):
    if item[0] in ('simple','literal'):continue
    if item[0] in ('band','pack','literal'):continue
    b=tighten(D,C,item);u=b[6];r=norm(u[None,:])[0]
    if r@pr<.002 or item[0]=='promote' or r@pr < (w@C[:len(w)]).max()+.004:
        S.append(b)
        C=np.vstack([C,r])
    if i%10==0 or i>=len(old)-6:
        v,pr,w=solve(C)
        print(i,len(C),v,round(time.time()-t0,3),flush=True)
        pickle.dump((D,[],S,C,w,pr),open(tag+'.bin','wb'))
        np.save(tag+'.npy',pr)
        if (w@C).max()<-1e-8:print('WIN');break
if __name__=='__main__':fit(*sys.argv[1:])

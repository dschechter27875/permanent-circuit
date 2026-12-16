from hj import *
def step(C,P,packs,D,U,lim=6):
    V,M,l=spot(P,200,packs)
    keys=np.argsort(M);did=set()
    for i in keys:
        c,y=packs[0][i]
        if M[i]>D-2.e-5 or len(did)>=lim:break
        if c in did:continue
        did.add(c)
        t=adapt(P,c,y,D,.000009);F,o=fee(P,c,y,t);F-=D
        for vec in [U,F[np.argmax(F@P)]]:
            b,L,O,gap=upgrade(C,vec,c,y,t,P,D,lim=20,tol=.00001)
            b+=2e-8
            if b@P<-3.e-6:
                print('cut rank',c,y,b@P,flush=True)
                return ('strong',c,y,t,L,O,b)
    return None
def run(tag,seed,n=110):
 D,_,S,C,w,P=pickle.load(open(seed+'.bin','rb'))
 cases=multi.menu(D);packs=getset(200)
 def add(item):
    nonlocal C
    S.append(item);C=np.vstack((C,norm(item[6][None,:])))
 def support(v):
    r=linprog(-v,A_ub=-C,b_ub=np.zeros(len(C)),A_eq=np.ones((1,86)),b_eq=[1],bounds=(0,None))
    return -r.fun,r.x
 for i in range(n):
    z,P,w=solve(C)
    print('PEAK',len(S),z,flush=True)
    if z<-1.e-8:print('WIN');break
    cand=sorted([(max(G@P),j,G) for j,v in enumerate(cases)for G in [planes(v)]])
    for v,j,G in cand[:4]:
        if v>=-1.e-6:continue
        b,W=hull(C,G,P)
        if b is None or b@P>=-1.e-6:continue
        print('COVER',cases[j][0],v,b@P,abs(W).max(),flush=True)
        add(('pack',0,cases[j],None,W[:,:-1],W[:,-1].toarray().ravel(),b))
        break
    else:
        G=cand[0][2]
        tries=[(support(G[j]),j) for j in range(8)]
        tries.sort(key=lambda z:-z[0][0])
        ok=False
        for (val,X),j in tries+[ ((0,P),3) ]:
            if val<-1.e-6:continue
            print('try',j+1,val,flush=True)
            hit=step(C,X,packs,D,-G[j])
            if hit is None:continue
            add(hit);ok=True;break
        if not ok:print('STUCK');break
    if i%4==0:save(tag,S,C,D)
 save(tag,S,C,D)
if __name__=='__main__':run(*sys.argv[1:])

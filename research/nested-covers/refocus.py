import root,rapid
from dn import *
def step(C,P,packs,D,U,lim=6):
    V,M,l=spot(P,200,packs)
    trials=[]
    seen=set()
    for i in M.argsort():
        if M[i]>D-1e-5:break
        c,y=packs[0][i]
        u=tuple(spec(c,y)[P[:c]>1e-9])
        if (c,u)in seen:continue
        seen.add((c,u))
        t=adapt(P,c,y,D,.000012);F,o=fee(P,c,y,t);F-=D;cost=(F@P).max()
        if cost<-2e-6:trials.append((cost,c,y,t,F[np.argmax(F@P)]))
    print('trial pool',len(trials),flush=True)
    for loss,c,y,t,V0 in sorted(trials)[:5]:
        for vec in [U,V0]:
            b,L,O,gap=upgrade(C,vec,c,y,t,P,D,lim=20,tol=.000003)
            b+=2e-8
            if b@P<-1e-6:
                print('cut rank',c,y,b@P,flush=True)
                return ('strong',c,y,t,L,O,b)
    return None
root.step=step
if __name__=='__main__':root.broad(*sys.argv[1:])

from nlocal import *
from math import ceil
def propose():
    import numpy as np,pickle
    import chunkgen
    result=[]
    for src in ['j931500','j932500','n930000','n925000','n910000']:
        z=pickle.load(open(src+'.bin','rb'))[-1]
        w=[max(0,round(float(x)*K))for x in z]
        w[z.argmax()]+=K-sum(w)
        u=search(w);plans=[]
        for c,h in [(14,5),(25,8),(40,12),(55,18),(65,20)]:
            for r in [470,490]:
                for g in [455,500]:
                    plan=[c,h,r,g,475]
                    score=max(chunkgen.cell(plan,z,i,np.arange(65)/64)[0].max()for i in [0,1])
                    plans.append((score,plan))
        trials=[chunkgen.propose(pl,z)for _,pl in sorted(plans)[:2]]
        obj=min(trials)[1]
        result.append([src,w,u,obj])
        print('profile',src,u,obj[0],flush=True)
    json.dump(result,open('stress.json','w'))
if __name__=='__main__':
    if 'generate'in sys.argv:propose()
    import diagv,diagr
    for src,w,u,ch in json.load(open('stress.json')):
        z=diagv.check(ch,w);r=diagr.check(ch,w)
        assert abs(z[0]-r[0])<=2 and z[1]==r[1]
        print('stress',src,'nested',val(w,u),'chunk',max(z,r),flush=True)

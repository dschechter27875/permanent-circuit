import verify,replay,diagv,diagr,point,json,sys
if not __debug__:raise ValueError('Assertions required')
W=json.load(open('plusw93896.json'))[0]['p']
for i,p in enumerate([W]+[x[1] for x in json.load(open('extra.json'))]):
 for name,f,g in [('diag',diagv.check,diagr.check),('local',point.verify1,point.verify2)]:
    obj=json.load(open(name+str(i)+'.json'))
    v=f(obj,p);w=g(obj,p)
    print(i,name,obj[0],v,w,flush=True)
    assert v[1]==w[1] and abs(v[0]-w[0])<=2

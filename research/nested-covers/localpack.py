import verify,replay,json,sys
from fractions import Fraction as F
K=10**12
W=json.load(open('plusw93896.json'))[0]['p']
examples=[W]+[x[1]for x in json.load(open('extra.json'))]+[json.load(open('new.json'))]
def qexact(w,u):
    assert sum(w)==K and min(w)>=0 and sum(w[:-1])>=u and len(w)==86
    c=next(j for j in range(1,86) if sum(w[:j])>=u)
    h=sum(F(r,i)for i,r in enumerate(w,1)if i>c)+F(sum(w[:c])-u,c)
    return -(-h.numerator//h.denominator),c
def val(w,v):
    u,q=v[:2]
    a,c=qexact(w,u)
    assert q>=a and q>=max(sum(F(r,max(i,b))for i,r in enumerate(w,1))-F(u,b)for b in range(1,86))
    x=verify.up(K*verify.packprice(v),verify.H)
    y=replay.ceildiv(K*replay.packed(v),replay.H)
    assert abs(x-y)<=1
    return max(x,y),c

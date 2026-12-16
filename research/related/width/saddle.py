"""Interval proof of the min-max equality on the 5,22 profile.
All operations except printing are integer or rational. No solver is used.
"""
from fractions import Fraction as F
from functools import lru_cache
if not __debug__:raise RuntimeError("Assertions required")
T=10**24
def ceil(a,b):return -(-a//b)
class I:
    __slots__=('l','h')
    def __init__(self,l,h):
        self.l=l;self.h=h
        assert l<=h
    def __add__(self,b):
        b=A(b);return I(self.l+b.l,self.h+b.h)
    __radd__=__add__
    def __neg__(self):return I(-self.h,-self.l)
    def __sub__(self,b):return self+(-A(b))
    def __rsub__(self,b):return A(b)+(-self)
    def __mul__(self,b):
        b=A(b)
        v=(self.l*b.l,self.h*b.l,self.l*b.h,self.h*b.h)
        return I(min(v)//T,ceil(max(v),T))
    __rmul__=__mul__
    def __truediv__(self,b):
        b=A(b);assert b.l>0
        return self*I(T*T//b.h,ceil(T*T,b.l))
    def __pow__(self,n):
        assert 0<=self.l and n>=1
        return I(self.l**n//T**(n-1),ceil(self.h**n,T**(n-1)))
    def __repr__(self):return '[%d, %d] / 10^24'%(self.l,self.h)
    def absmax(self):return max(abs(self.l),abs(self.h))
def A(v):
    if isinstance(v,I):return v
    q=F(v)*T
    return I(q//1,-(-q//1))
def box(a,b):return I(A(a).l,A(b).h)
def pos(t):return I(max(0,t.l),max(0,t.h))
def mx(a,b):return I(max(a.l,b.l),max(a.h,b.h))
@lru_cache(None)
def ln_point(n):
    # 1 <= n/T <= 2, sum of positive odd terms through degree 59.
    assert T<=n<=2*T
    x=(n-T)*T//(n+T)
    val=0;power=x
    for j in range(1,60,2):
        val+=2*power//j
        power=power*x*x//(T*T)
    # Truncating x costs at most 9/4 units in the whole series.
    # Truncated powers lose < 9/8 units each for fixed x,
    # plus one final floor per term. Tail <= 3T/3^61 < 1.
    return I(val,val+150)
LN2=ln_point(2*T)
@lru_cache(None)
def log_point(n):
    assert n>0
    k=0
    while n<T:n*=2;k-=1
    assert n<=2*T
    return k+ln_point(n)/LN2
def log2(v):return I(log_point(v.l).l,log_point(v.h).h)
def H(z):return -z*log2(z)-(1-z)*log2(1-z)
def hp(z):return log2(1-z)-log2(z)
def hpp(z):return A(-1)/(LN2*z*(1-z))
P=A('.545');Q=1-P
def counts(x,y):
    return P*(1-x)**4,Q*(1-y)**21
def mask(x,y):
    u,v=counts(x,y)
    return (1-mx(x,y))*H(u+v)+pos(x-y)*H(v)+pos(y-x)*H(u)
def deriv(x,y):
    assert x.l>=y.h
    u,v=counts(x,y)
    ux=-4*P*(1-x)**3;vy=-21*Q*(1-y)**20
    uxx=12*P*(1-x)**2;vyy=420*Q*(1-y)**19
    z=u+v
    dx=-H(z)+(1-x)*hp(z)*ux+H(v)
    dy=(1-x)*hp(z)*vy-H(v)+(x-y)*hp(v)*vy
    xx=-2*hp(z)*ux+(1-x)*(hpp(z)*ux*ux+hp(z)*uxx)
    xy=-hp(z)*vy+(1-x)*hpp(z)*ux*vy+hp(v)*vy
    yy=(1-x)*(hpp(z)*vy*vy+hp(z)*vyy)-2*hp(v)*vy+(x-y)*(hpp(v)*vy*vy+hp(v)*vyy)
    return dx,dy,xx,xy,yy
def root():
    x=A('.07254683545559472');y=A('.05440050877354535')
    rad=A('0.0000000000000001')
    X=x+I(-rad.h,rad.h);Y=y+I(-rad.h,rad.h)
    b=A('.0973');c=A('-.0733');d=A('.0355')
    assert (b*d-c*c).h<0
    gx,gy=deriv(x,y)[:2]
    xx,xy,yy=deriv(X,Y)[2:]
    # x -> x - B grad(M) is a contraction into the box.
    for err,m,n in [(b*gx+c*gy,1-b*xx-c*xy,-b*xy-c*yy),
                    (c*gx+d*gy,-c*xx-d*xy,1-c*xy-d*yy)]:
        assert err.absmax()*2<rad.l and (m.absmax()+n.absmax())*2<T
    D=mask(X,Y)
    assert A('.93294080308159').h<D.l and D.h<A('.93294080308161').l
    assert log2(A('1.909163689529')).h<D.l and log2(A('1.909163689530')).l>D.h
    print('Root box',X,Y,'value',D,flush=True)
    return X,Y,D
X,Y,D=root()
slope=A(7)/18
t=Y+slope*X
def cover(start,end,predicate,label):
    todo=[(F(start),F(end),0)];cells=depth=0
    while todo:
        a,b,k=todo.pop()
        if predicate(box(a,b)):
            depth=max(depth,k);cells+=1
        else:
            assert k<50,(label,a,b)
            m=(a+b)/2
            todo.extend([(a,m,k+1),(m,b,k+1)])
    print(label,cells,'depth',depth,flush=True)
def crossing(x):
    y=t-slope*x
    if y.h<0:return True
    y=pos(y)
    if x.h-x.l>T//20:return False
    if x.l>A('.071').h and x.h<A('.074').l and x.l>y.h:
        # Local line direction. A separate whole-neighborhood check
        # validates the stationary comparison.
        return True
    return mask(x,y).l>D.h
def curvature(x):
    y=t-slope*x
    xx,xy,yy=deriv(x,y)[2:]
    return (xx-2*slope*xy+slope*slope*yy).l>0
def sweep(y):
    u,v=counts(X,y)
    dv=(1-X)*hp(u+v)+(X-y)*hp(v)
    if not (u.l+v.l>T//2 and dv.h<0):return False
    if y.l>A('.053').h and y.h<A('.056').l:return True
    return mask(X,y).h<D.l
# The line lies in 0 <= x <= .213 on the unit square.
assert (t-slope*A('.213')).h<0 and t.h<T
cover('.071','.074',curvature,'positive line curvature')
cover('0','.213',crossing,'separating line')
cover('.053','.056',lambda y:deriv(X,y)[4].h<0,'negative vertical curvature')
cover('0','.068',sweep,'second sweep')
# The crude row entropy bound is enough in all remaining stages.
assert X.h<T//10 and H(P*(1-(1-X)**4)).h+X.h<D.l
assert A('.932').h<D.l
assert T-X.l<D.l
print('PASS')

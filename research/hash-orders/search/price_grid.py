"""Independent integer replay of the final witness. No Lean, optimizer, or float arithmetic.
Run without -O. The Python audit is supplemental and is not used by the proof.
"""
from pathlib import Path
from functools import lru_cache
from hashlib import sha256

if not __debug__:
    raise RuntimeError("Run Python without -O")
G=10**12              # spacing of input coordinates, also scale for the log prices
H=10**18              # cap units
S=10**22              # scale for price parameters
D=944524929*10**9

def series(x,y):
    # Lower sum for G ln(x/y) in 20 terms, rounding down once per term
    a,b=x-y,x+y
    p,q=2*G*a,b
    total=0
    for j in range(1,40,2):
        total+=p//(j*q)
        p*=a*a
        q*=b*b
    return total

ln2=series(2,1)
@lru_cache(maxsize=131072)
def price(a,b):
    assert a>0 and b>0 and a<=b<<128 and b<=a<<128
    k=0
    while a<b:
        a*=2
        k-=1
    while a>=2*b:
        b*=2
        k+=1
    assert b<=a<2*b
    return k*G+((series(a,b)+21)*G+ln2-1)//ln2

def slopes(y1,y2,y,maxdegree):
    # Return exact tangent of z^d at (y1+y2)/(2G), evaluated at y/G.
    # The derivative form below avoids any division at z = 0.
    yield 1,1
    s=y1+y2
    delta=2*y-s
    prev,den=1,2*G
    for d in range(1,maxdegree+1):
        yield prev*(s+d*delta),den
        prev*=s
        den*=2*G

def test():
    raw=Path(__file__).with_name('previous.txt').read_bytes()
    print('anchor sha256',sha256(raw).hexdigest(),flush=True)
    book=raw.decode('ascii').split('\n\n')
    assert len(book)==326
    U=[];out=[]
    weighted=[0]*86
    tests=spans=0
    for i,block in enumerate(book):
        header,*lines=block.splitlines()
        c,k,r,scale,w,*u=map(int,header.split(','))
        assert len(u)==86 and 0<=k<c<=85 and 0<=r<G//2 and scale>0 and w>=0
        weighted=[a+w*b for a,b in zip(weighted,u)]
        end=[r,0,0]
        for line in lines:
            spans+=1
            m,l,h,x,v,z,y,*rest=map(int,line.split(','))
            assert m in (0,1,2) and 0<=l<h<=G//2 and l==end[m]
            end[m]=h
            assert 0<x<=S and min(v,z,y)>0 and z*y<=S*S
            if m==2:
                assert h<=r and v>=S
                if not l and not k: assert x*v<=S*S
            J,L,A,B,V,W,T=(price(a,b) for a,b in
                [(S+x,S),(S,x),(S+v,S),(S,v),(S+z,S),(S+y,S),(S*S,z*y)])
            for t in (l,h):
                beta,count,*rest=rest
                assert beta>0 and count>=0
                rhs=[scale*a for a in u]
                for j in range(count):
                    idx,coef=rest[2*j:2*j+2]
                    assert 0<=idx<i and coef>=0
                    rhs=[a-coef*b for a,b in zip(rhs,U[idx])]
                rest=rest[2*count:]
                X=(0,t,r-t)[m]
                Y=G-(r if m==2 else t)
                basic=Y*J+X*A+G*W
                slopes_y=list(slopes(G-l,G-h,G-t,c))
                row=[]
                for a,cap in enumerate(rhs,1):
                    # 'num/den' equals G^2 times the tangent fee.
                    if a>c:
                        num,den=(basic+X*B+(G-Y)*V)*a+G*T,a
                    elif a>k and m==1:
                        num,den=basic,1
                    elif a>k and m==2:
                        p,den=slopes_y[a-1]
                        num=basic*den+max(0,Y*L+X*B)*(den-p)
                    else:
                        if m==2: p,den=Y**a,G**a
                        else: p,den=slopes_y[a]
                        num=(basic+(X*B if a<=k else 0))*den+L*(Y*den-G*p)
                    assert beta*H*num <= (cap+beta*D)*den*G*G,(i,m,t,a)
                    row.append(-(-num*10**16//(den*G*G)))
                    tests+=1
                out.append(row)
            assert rest==[]
        assert end[0]==G//2 and (not k or end[1]==r) and end[2]==r
        U.append(u)
        if i%50==49:print('rows checked',i+1,flush=True)
    assert spans==35865 and tests==2*86*spans and max(weighted)<0
    print('PASS',len(U),'rules,',spans,'spans,',tests,'endpoint inequalities.')
    print('Largest final weighted cap',max(weighted),'at size',1+weighted.index(max(weighted)))
    import numpy as np
    return np.array(out,dtype=np.int64)

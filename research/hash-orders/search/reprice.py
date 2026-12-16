"""Optional numerical search. A complete proof is checked separately in ../proof.
Run in an unpacked, writable copy of this directory with the documented dependencies.
"""
from price_grid import test
from scipy.optimize import brentq
import time
from pathlib import Path
import numpy as np
import sys
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, bmat,eye
P=Path(__file__).resolve().parent
book=P/'previous.txt'
N=86
opts=dict(primal_feasibility_tolerance=1.e-9,dual_feasibility_tolerance=1.e-9)
def game(U):
 scale=np.maximum(abs(U).max(axis=1),1e-12)
 r=linprog(np.r_[np.zeros(len(U)),1], np.c_[(U/scale[:,None]).T,-np.ones(N)],np.zeros(N),[np.r_[np.ones(len(U)),0]],[1],bounds=[(0,None)]*len(U)+[(None,None)],method='highs-ds',options=opts)
 assert r.success
 return r.fun,r.x[:-1]/scale,-r.ineqlin.marginals

def table_inputs():
    import numpy as np
    from scipy.sparse import csr_matrix
    from scipy.optimize import linprog
    import sys
    from pathlib import Path
    book=Path(P/"previous.txt").read_text().split('\n\n')
    tables=[]
    u0=[]
    w0=[]
    a=np.arange(1,87)
    G=10**12
    for i,block in enumerate(book):
        (head,*rows)=block.splitlines()
        c,k,r,scale,w,*u=map(int,head.split(','))
        w0.append(w);u0.append(u)
        t=[];B=[];I=[];J=[];Y=[]
        for row in rows:
            m,l,h,x,v,z,y,*rest=map(int,row.split(','))
            for h1 in (l,h):
                b,count,*rest=rest
                for j,v1 in zip(rest[:2*count:2],rest[1:2*count:2]):
                    I.append(len(t));J.append(j);Y.append(v1/scale)
                rest=rest[2*count:]
                t.append((m,h1/G,(l+h)/(2*G),x/1e22,v/1e22,z/1e22,y/1e22))
                B.append(b/scale)
        m,h,mid,x,v,z,y=np.array(t).T[:,:,None]
        X=np.where(m==0,0,np.where(m==1,h,r/G-h))
        Z=np.where(m==2,1-r/G,1-h)
        def tangent(p):
            return (1-mid)**p+(mid-h)*p*(1-mid)**(p-1)
        basic=Z*np.log2(1+x)+X*np.log2(1+v)+np.log2(1+y)
        L=-np.log2(x);F=-np.log2(v)
        tail=X*F+(1-Z)*np.log2(1+z)-np.log2(z*y)/a
        first=X*F+L*(Z-np.where(m==2,Z**a,tangent(a)))
        second=np.where(m==1,0,np.where(m==2,np.maximum(0,Z*L+X*F)*(1-tangent(a-1)),L*(Z-tangent(a))))
        price=basic+np.where(a<=k,first,np.where(a<=c,second,tail))
        tables.append((price,np.array(B)[:,None],csr_matrix((Y,(I,J)),(len(t),i))))
    return tables
tables=table_inputs()
def recalc(d):
 A=np.empty((len(tables),N))
 for i,(f,b,l) in enumerate(tables): A[i]=(b*(f-d)+l@A[:i]).max(0)
 return A
from scipy.optimize._highspy import _core
class LP:
 def __init__(self,A,obj):
    self.A=A
    h=_core._Highs(); h.setOptionValue('output_flag',False)
    h.setOptionValue('presolve','off')
    for opt in opts:h.setOptionValue(opt,1.e-9)
    self.h=h
    h.addVars(N,np.zeros(N),np.ones(N)*1e30)
    B=csr_matrix(np.vstack([np.ones(N),A]))
    h.addRows(len(A)+1,np.r_[1.,np.zeros(len(A))],np.r_[1.,np.ones(len(A))*1e30],B.nnz,B.indptr,B.indices,B.data)
    self.ix=np.arange(N,dtype=np.int32)
    h.changeColsCost(N,self.ix,obj)
 def one(self,f):
    h=self.h;j=len(self.A)+1
    h.addRow(0.,1e30,N,self.ix,f)
    h.run()
    opt=h.getModelStatus()==_core.HighsModelStatus.kOptimal
    if opt:
        z=h.getSolution()
        v=np.array(z.row_dual[1:]).clip(0,None)
    h.deleteRows(1,np.array([j],np.int32))
    if opt:return v[:-1],v[-1]
def play(d,c,mode):
 Uref=recalc(.944524929)
 A=np.zeros_like(Uref)
 co=[];ctr=0; t=time.time()
 for i,(f,b,l) in enumerate(tables):
    l=l.toarray();x=f-d
    last=A[:i]
    bm=b.copy();lm=l.copy()
    AA=b*x+l@last
    if i>=29:
      sc=np.maximum(abs(last).max(1),1.e-12)
      targ=Uref[i] if mode==1 else AA.max(0)
      B=last/sc[:,None]
      h=LP(B,targ)
      dist=(AA-targ).max(1)
      for j in np.where(dist>=-float(c))[0]:
        w=h.one(x[j])
        if w is None:continue
        z,g=w;g=max(g,1.e-6)
        new=g*x[j]+z@B
        if (new-targ).max()<dist[j]-1e-10 and g<1e6:
            bm[j]=g;lm[j]=z/sc
            AA[j]=new;ctr+=1
    co.append((bm,csr_matrix(lm)))
    A[i]=AA.max(0)
    if (i+1)%25==0 or i==len(tables)-1:
      v,w,p=game(A[:i+1])
      print(i,v,'changed',ctr,'dt',round(time.time()-t,1),'delta',np.max(A[i]-Uref[i]),flush=True)
      if v<0:break
 print('end',v,flush=True)
 return co
def fees():
 fee=test()
 return np.split(fee,np.cumsum([len(f) for f,b,l in tables])[:-1])
def val(d,co,f):
 A=np.zeros((len(co),86))
 for i,(b,l) in enumerate(co):
    A[i]=(b*((f[i]-round(d*1e16))/1e16)+l@A[:i]).max(0)
 return A
def evaluate(d,co,f):
 A=val(d,co,f);v,w,p=game(A)
 return v,w,A
def step(targ,orig,d,cut):
 A=np.empty_like(targ)
 co=[]; count=0;t=time.time()
 for i,((b,l),f) in enumerate(zip(orig,fs)):
    boo=b.copy();ll=l.toarray();x=(f-round(d*1e16))/1e16;last=A[:i]
    AA=b*x+ll@last
    ref=targ[i]
    if i>=29:
      sc=np.maximum(abs(last).max(1),1.e-7)
      B=last/sc[:,None]
      h=LP(B,ref)
      dist=(AA-ref).max(1)
      for j in np.where(dist>=-cut)[0]:
        w=h.one(x[j])
        if w is None:continue
        z,g=w;g=max(g,1.e-6)
        new=g*x[j]+z@B
        if (new-ref).max()<dist[j]-1e-9 and g<1e6:
            boo[j]=g;ll[j]=z/sc
            AA[j]=new;count+=1
    co.append((boo,csr_matrix(ll)))
    A[i]=AA.max(0)
    if abs(A[i]).max()>1.e6:print('blowup',i,flush=True);return
    if (i+1)%25==0 and i>215:
        v,w,_=game(A[:i+1])
        if v<0:break
 U=A[:len(co)]
 v,w,_=game(U)
 print('trial',d,v,len(co),count,'time',round(time.time()-t,1),flush=True)
 return v,co,U
def make(co,rate,out):
 root=P/out
 root.mkdir(exist_ok=False)
 d=rate/1e9
 v,w,A=evaluate(d,co,fs)
 print('lp',v,flush=True)
 assert v<0
 H=10**18;scale=10**17
 ww=[round(x*1.e20) for x in w]
 keep={i for i,x in enumerate(ww) if x}
 for i in reversed(range(len(co))):
    if i in keep:keep.update(map(int,co[i][1].indices))
 pos={i:j for j,i in enumerate(sorted(keep))}
 U=[];rows=[];tot=[0]*86;num=0
 for i,block in enumerate(book.read_text().split('\n\n')):
    if i not in keep:continue
    head,*lines=block.splitlines()
    c,k,r,*_=map(int,head.split(','))
    b,l=co[i];l=l.tocsr()
    up=[-10**65]*86
    rules=[]
    for j,line in enumerate(lines):
        rule=line.split(',')[:7]
        for e in (2*j,2*j+1):
            beta=round(b[e,0]*scale);assert beta>0
            coef=[(pos[idx],round(x*scale)) for idx,x in zip(l.indices[l.indptr[e]:l.indptr[e+1]],l.data[l.indptr[e]:l.indptr[e+1]]) if round(x*scale)>0]
            rule+=[str(beta),str(len(coef))]+[str(d) for p in coef for d in p]
            u=[beta*(100*int(x)-rate*10**9) for x in fs[i][e]]
            for idx,x in coef:u=[a+x*b0 for a,b0 in zip(u,U[idx])]
            up=[max(a,-(-b0//scale)) for a,b0 in zip(up,u)]
        num+=1
        rules.append(','.join(rule))
    U.append(up)
    tot=[a+ww[i]*b0 for a,b0 in zip(tot,up)]
    rows.append(','.join(map(str,[c,k,r,scale,ww[i]]+up))+'\n'+'\n'.join(rules))
 print('check',len(rows),num,max(tot),float(2**(d+.254e-9)),flush=True)
 assert max(tot)<0
 (root/'anchors.txt').write_text('\n\n'.join(rows))
 (root/'map.txt').write_text(' '.join(str(j+1) for j in sorted(keep))+'\n')
 (root/'audit_anchors.py').write_text((P/'oldchecker.py').read_text().replace('944524929',str(rate)).replace('==326','=='+str(len(rows))).replace('==35865','=='+str(num)))
 (root/'data.txt').write_text(f'{rate} {len(rows)} {num}\n')

if __name__=='__main__':
    d=.944519
    co=play(d,1.e-5,1)
    fs=fees()
    for it in range(10):
        d0=brentq(lambda z:evaluate(z,co,fs)[0],d-.000001,d+.000005,xtol=1.e-12)
        print('round',it,'boundary estimate',d0,flush=True)
        nxt=d0-2.e-6
        nv=step(val(d0+1e-8,co,fs),co,nxt,4.e-6)
        if nv is None:raise ArithmeticError('unstable numerical pass')
        v,co,cur=nv
        d=nxt
    make(co,944517640,'generated')

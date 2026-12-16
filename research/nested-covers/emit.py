from synthesize import *
import pickle
def emitall(tag,partial=False):
 d,_,S,C,w,P=pickle.load(open(tag+'.bin','rb'))
 if partial:keep=set(range(len(S)))
 else:
    assert np.max(w@C)<-1e-9
    keep=set(np.where(w>1.e-14)[0])
    for j in range(len(S)-1,-1,-1):
        if j in keep and S[j][0] not in ('simple','literal'):keep.update(S[j][4].indices)
 ids=sorted(keep);out=[]
 for j in ids:
    v=S[j]
    if v[0]=='literal':out.append(v[1])
    elif v[0]=='pack':
        typ,c,y,t,L,O,b=v
        idxs=[j0 for j0 in ids if j0<j]
        rows=[[vec(x[idxs]),max(0,round(float(z)*R))]for x,z in zip(L.toarray(),O)]
        out.append(['A',y,rows,enc(max(abs(b).max(),1e-6)),[round(float(x)*R)for x in b]])
    elif v[0]=='simple':
        _,c,P=v
        m=sum(P[c:])/2;q=sum(P[c:]/a[c:]);u=max(1.e-13,e[:c]@P[:c]);b=min(m/(1+m),q);m+=1.e-13;b+=1.e-14
        out.append(['H',c,odds([u/(1-u),1,b/(m-b),b/(1-b)])])
    else:
        typ,c,y,t,L,O,b,*args=v
        rows=[]
        idxs=[j0 for j0 in ids if j0<j]
        for i,(row,o) in enumerate(zip(L.toarray(),O)):
            rows.append([vec(row[idxs]),[[enc(z),[enc(v) for v in o1] if typ=='promote' else odds(o1)]for z,o1 in o]])
        post=[rows,enc(max(abs(b).max(),1.e-6)),[round(float(x)*R)for x in b]]
        if typ=='promote':out.append(['P',y,[[round(float(x)*T)for x in h]for h in t],*post])
        elif typ=='band':out.append(['B',y,[round(float(x)*T)for x in t],*post])
        else:out.append(['M' if args else 'R',spec(c,y).tolist(),[round(float(x)*T) for x in t],*post,*args])
 data=[round(d*10**9),out,vec(w[ids])]
 fn=Path(tag+'.xz');fn.write_bytes(lzma.compress(json.dumps(data,separators=(",",":")).encode(),preset=2))
 print(fn,fn.stat().st_size,len(ids),sum(u[0]=='P' for u in out))
if __name__=='__main__':emitall(sys.argv[1],len(sys.argv)>2)

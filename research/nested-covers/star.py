"""Integer controls for synchronized cuts. Each hidden matching is recoverable."""
from collections import Counter
from itertools import combinations,product,permutations
from math import factorial,prod
def split_join(shape,K):
    # Two or three identities in each nonempty region. Assign labels and check diagonal contraction.
    active=[(b,i) for i,b in enumerate(shape)if b]
    a=sum(shape);coef=(-1)**(a-1)*factorial(a-1)
    for t in (1,2,3):
        ref,nxt=active[0],active[1:]
        U=range(t)
        assignments=list(product(range(2),repeat=t))
        tables=[{k:prod(1+v*(b+i+3)+j*i for j,v in enumerate(k))for k in assignments}for b,i in active]
        reduced=[]
        for tab in tables:
            c=Counter()
            for key,v in tab.items():c[sum(key)]+=v
            reduced.append(c)
        lhs=0
        for colors in assignments:
            for rest in product(list(permutations(U)),repeat=len(nxt)):
                lhs+=coef**t*tables[0][colors]*prod(tab[tuple(colors[i]for i in p)]for p,tab in zip(rest,tables[1:]))
        rhs=coef**t*sum(prod(tab[j]for tab in reduced)*(factorial(j)*factorial(t-j))**len(nxt) for j in range(t+1))
        assert lhs==rhs
def moving():
    for seq in set(permutations((1,1,1,1,2,2,2,3))):
        c=Counter();hits=[0]
        for i in seq:
            c[i]+=1;hits.append(int(c[1]>=2)+int(c[2]>=2)+c[3])
        for a in range(1,5):
            sel=[i for i in range(1,len(hits))if hits[i]==a and (seq[i-1]==3 or seq[:i].count(seq[i-1])==2)]
            assert sel==([hits.index(a)] if a in hits else [])
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    for k in (2,3,4):
        for shape in product(range(3),repeat=k):
            if sum(i>0 for i in shape)>1:split_join(shape,k)
    moving()
    print('PASS weighted diagonal joins with two columns over 2, 3, 4 regions and monotone activation controls')

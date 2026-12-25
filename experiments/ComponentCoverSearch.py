from math import gcd,lcm
from fractions import Fraction
from collections import defaultdict
def components(a,b,P,D=None):
    ns=list(range(a,b+1)) if D is None else sorted(D)
    par={n:n for n in ns}
    def find(x):
        while par[x]!=x:
            par[x]=par[par[x]];x=par[x]
        return x
    def union(x,y):
        x,y=find(x),find(y)
        if x!=y:par[y]=x
    seen={}
    for d in ns:
        k=d
        p=2
        while p*p<=k:
            if k%p==0:
                if p>P:
                    if p in seen:union(d,seen[p])
                    else:seen[p]=d
                while k%p==0:k//=p
            p+=1
        if k>max(P,1):
            if k in seen:union(d,seen[k])
            else:seen[k]=d
    cs=defaultdict(list)
    for d in ns:cs[find(d)].append(d)
    return list(cs.values())
def smooth(d,P):
    v=1
    for p in range(2,P+1):
        while d%p==0:d//=p;v*=p
    return v
def check(a,b,P):
    D=set(range(a,b+1)); changes=0
    while True:
        cs=components(a,b,P,D)
        gone=set()
        weights={}
        for j,c in enumerate(cs):
            B=lcm(*(smooth(d,P) for d in c))
            cap=sum((Fraction(1,d) for d in c),Fraction())
            weights[j]=Fraction(1,B)
            if cap<weights[j]:gone.update(c)
        if not gone:break
        changes+=len(gone);D-=gone
        if a not in D or b not in D or any(d not in D and d+1 not in D for d in range(a,b)):
            return 'omit',changes,None
    comp={d:i for i,c in enumerate(cs) for d in c}
    # edges whose one endpoint absent force the other component active
    forced={comp[a],comp[b]}
    edges=set()
    for d in range(a,b):
        u,v=comp.get(d),comp.get(d+1)
        if u is None:forced.add(v)
        elif v is None:forced.add(u)
        elif u==v:forced.add(u)
        else:edges.add(tuple(sorted([u,v])))
    cost=sum((weights[i] for i in forced),Fraction())
    used=set(forced)
    for u,v in sorted(edges,key=lambda e:min(weights[e[0]],weights[e[1]]),reverse=True):
        if u not in used and v not in used:
            used.update([u,v]);cost+=min(weights[u],weights[v])
    return 'cover' if cost>1 else 'pass',changes,float(cost)
if __name__=='__main__':
    found=[]; tests=0
    for a in range(10,220):
      for b in range((2718*a)//1000, (7*a)//2+1,max(1,a//20)):
       for p in [2,3,5,7,11,13]:
        k,n,c=check(a,b,p);tests+=1
        if k=='cover':found.append((a,b,p,n,c))
    print('tested',tests,'cover hits',len(found),found[:30])

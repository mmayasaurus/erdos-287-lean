from itertools import combinations
from collections import Counter
from math import comb
def dp(p,js,by_size=False):
    k=[[0]*p for _ in range(len(js)+1)] if by_size else [0]*p
    if by_size:k[0][0]=1
    else:k[0]=1
    for j in js:
        w=pow(j,-1,p)
        if by_size:
            for s in range(len(js),0,-1):
                k[s]=[v+k[s-1][(x-w)%p] for x,v in enumerate(k[s])]
        else:k=[v+k[(x-w)%p] for x,v in enumerate(k)]
    return k
def audit(p,J,kernels,B,order=3):
    stats=[Counter() for _ in kernels]
    for d in range(4):
        for A in combinations(J,d):
            js=[j for j in J if j not in A]
            K=dp(p,js); V=sum(pow(j,-1,p) for j in js)%p
            short=Counter(sum(pow(j,-1,p) for j in U)%p for r in range(len(js)+1) if r<=order or len(js)-r<=order for U in combinations(js,r))
            for k,st in zip(kernels,stats):
                g,den=k
                N=[sum(v*K[(x-i)%p] for i,v in g.items()) for x in range(p)]
                assert sum(N)==den*2**len(js)
                assert N[0]>=den
                assert all(N[x]==N[(V-x)%p] for x in range(p))
                st['nodes']+=1;st['neg']+=sum(v<0 for v in N);st['holes']+=N.count(0);st['occupancy_deficit']+=sum(N[x]==0 for x in short);st['multiplicity_deficit']+=sum(N[x]<den*v for x,v in short.items())
                for r in range(d+1):
                    for U in combinations(A,r):
                        x=-sum(pow(j,-1,p) for j in U)%p
                        st['false_accept']+=K[x]==0 and N[x]>0
                        st['false_reject']+=K[x]>0 and N[x]==0
                if A==B:
                    x=-sum(pow(j,-1,p) for j in A)%p
                    print('target',p,'kernel',g,'x',x,'true',K[x],'alternative',N[x],'/ ',den,flush=True)
    for st in stats:print(p,dict(st),flush=True)
def pairkernel(a,b,c,d):return {0:1,a:1,-a:1,b:1,-b:1,c:-1,-c:-1,d:-1,-d:-1}
audit(331,list(range(2,18)),[({0:-1,154:1,-154:1},1),({0:-2,85:1,-85:1,154:1,-154:1},2),(pairkernel(38,116,77,105),1),(pairkernel(38,144,77,104),1)],(2,9,14))
audit(23,list(range(5,15)),[({0:-1,2:1,-2:1},1)],(6,7,8))
# independently recover all 153 off-pair binary ranks, using integer row bitsets
p=1409;J=list(range(1,19)); pairs=list(combinations(J,2)); triples=list(combinations(J,3))
rows=[]
for A in triples:
    K=dp(p,[j for j in J if j not in A]);bits=sum(((K[i]+K[p-i])%2)<<(i-1) for i in range(1,(p+1)//2));rows.append((set(A),bits))
def rank(xs):
    bases={}
    for x in xs:
        while x:
            k=x.bit_length()
            if k in bases:x^=bases[k]
            else:bases[k]=x;break
    return len(bases)
rs=Counter(rank(x for A,x in rows if not set(B)<=A) for B in pairs)
print('off-pair ranks',rs,flush=True)

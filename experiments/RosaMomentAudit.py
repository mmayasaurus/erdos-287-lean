from itertools import combinations
from collections import Counter
from math import comb
p=331; J=range(2,18); B={2,9,14}
def vector(R,sgn):
    v=[1]+[0]*(p-1)
    for j in R:
        w=pow(j,-1,p)
        v=[x+sgn*v[(i-w)%p] for i,x in enumerate(v)]
    return v
def conv(a,h):
    return [sum(v*a[(i-j)%p] for j,v in enumerate(h) if v) for i in range(p)]
def ordinary(a,b,c,d):
    g=[0]*p;g[0]=1
    for s,k in [(a,1),(b,1),(c,-1),(d,-1)]:g[s]+=k;g[-s]+=k
    return g
nodes=[A for d in range(4) for A in combinations(J,d)]
for g,hl in zip([ordinary(38,116,77,105),ordinary(38,144,77,104)],open('RosaMomentsWitness.txt')):
    h=[0]+list(map(int,hl.split()));assert len(h)==166;h+=h[1:][::-1]
    totals=Counter();data={}
    for A in nodes:
        R=[j for j in J if j not in A]; m=len(R)
        K=vector(R,1);D=vector(R,-1)
        U=conv(K,g);F=conv(D,h)
        E=[(u+d)//2 for u,d in zip(U,F)];O=[(u-d)//2 for u,d in zip(U,F)]
        assert all((u+d)%2==0 for u,d in zip(U,F))
        assert sum(E)==sum(O)==2**(m-1)
        V=sum(pow(j,-1,p) for j in R)%p
        assert all(E[i]==(E if m%2==0 else O)[(V-i)%p] for i in range(p))
        assert all(sum(pow(i,j,p)*x for i,x in enumerate(F))%p==0 for j in range(m))
        L=[Counter(),Counter()]
        for r in range(m+1):
            if r<=3 or m-r<=3:
                for S in combinations(R,r):L[r%2][sum(pow(i,-1,p) for i in S)%p]+=1
        fail=any(E[i]<L[0][i] or O[i]<L[1][i] for i in range(p))
        if fail:totals['fail_depth_'+str(len(A))]+=1
        if len(set(A)-B)<=1:
            assert not fail; totals['local_nodes']+=1; data[A]=(U,F)
        if set(A)==B:
            totals['ordinary_moment_delta']=sum(i*i*(u-k) for i,(u,k) in enumerate(zip(U,K)))%p
            totals['true_target']=K[241];totals['alternative_target']=U[241]
            totals['incompatible_exact_signed']=sum((u+d)%2!=0 or (u+d)//2<L[0][i] or (u-d)//2<L[1][i] for i,(u,d) in enumerate(zip(U,D)))
    for A,(U,F) in data.items():
        for j in J:
            T=tuple(sorted(set(A)|{j}))
            if j in A or T not in data: continue
            U2,F2=data[T]; w=pow(j,-1,p)
            assert all(U[i]==U2[i]+U2[(i-w)%p] and F[i]==F2[i]-F2[(i-w)%p] for i in range(p)); totals['edges']+=1
    print(dict(totals),flush=True)

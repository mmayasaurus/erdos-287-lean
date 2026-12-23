exec(open('RosaCountAudit.py').read().split('audit(331')[0])
p=1409;J=list(range(1,19));B={13,17};x=121
triples=[A for A in combinations(J,3) if not B<=set(A)]
def coef(A,x):
    K=dp(p,[j for j in J if j not in A])
    return [K[(x-i)%p]+K[(x+i)%p]-2*K[x] for i in range(1,(p+1)//2)]
C=[coef(A,0) for A in triples];tar=coef(B,x)
basis={}
for j,r in enumerate(C):
    v=sum((x%2)<<i for i,x in enumerate(r));u=1<<j
    while v:
        k=v.bit_length()
        if k in basis:v^=basis[k][0];u^=basis[k][1]
        else:basis[k]=(v,u);break
print('rank',len(basis))
def solve(t):
    v=sum((x%2)<<i for i,x in enumerate(t));u=0
    while v:
        k=v.bit_length();v^=basis[k][0];u^=basis[k][1]
    return [i for i in range(len(C)) if (u>>i)&1]
coeff=[0]*len(C);rem=tar[:]
for b in range(3):
    sol=solve(rem)
    for j in sol:coeff[j]+=2**b
    rem=[(r-sum(C[j][i] for j in sol))//2 for i,r in enumerate(rem)]
    print('bit',b,'used',len(sol))
assert all((t-sum(a*r[i] for a,r in zip(coeff,C)))%8==0 for i,t in enumerate(tar))
# Check if alternative basis orders produce sparser certificates.
import random
best=coeff
for seed in range(12):
    order=list(range(len(C)));random.Random(seed).shuffle(order);basis={}
    for j in order:
        v=sum((x%2)<<i for i,x in enumerate(C[j]));u=1<<j
        while v:
            k=v.bit_length()
            if k in basis:v^=basis[k][0];u^=basis[k][1]
            else:basis[k]=(v,u);break
    coeff=[0]*len(C);rem=tar[:]
    for b in range(3):
        sol=solve(rem)
        for j in sol:coeff[j]+=2**b
        rem=[(r-sum(C[j][i] for j in sol))//2 for i,r in enumerate(rem)]
    if sum(a!=0 for a in coeff)<sum(a!=0 for a in best):best=coeff
print('nonzero',sum(a!=0 for a in best))
print('verify',all((t-sum(a*r[i] for a,r in zip(best,C)))%8==0 for i,t in enumerate(tar)))
import json
json.dump([[list(A),a] for A,a in zip(triples,best) if a],open('RosaMod8Combination.json','w'))

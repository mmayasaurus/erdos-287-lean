from math import lcm
from sympy import factorint
from functools import lru_cache
@lru_cache(None)
def no_cofactor(p,K,j):
    if K>=p:return False
    if K>24:return False
    target=(-pow(j,-1,p))%p
    vals={0}
    for k in range(1,K+1):
        if k==j:continue
        v=pow(k,-1,p)
        vals|={(r+v)%p for r in vals}
        if target in vals:return False
    return True
def omitted(n,M):
    for p,a in sorted(factorint(n).items(),reverse=True):
        p=int(p);a=int(a)
        Q=p**a
        # use top exponent of p <= M, not merely valuation of n
        if Q*p<=M:continue
        if no_cofactor(p,M//Q,n//Q):
            return p,a,M//Q,n//Q
    return None
for a in range(1,25):
    Q=13**a;M=5*Q
    # bound factorization effort for this test, exact for small a
    if a>12:break
    x=omitted(3*Q-1,M);y=omitted(5*Q-1,M)
    print(a,Q,x,y,flush=True)
from sympy import primerange
from itertools import combinations
# find prime/cofactor menus where each cofactor is individually possible
# but some pair in the upper half is incompatible.
motifs=[]
for K in range(3,16):
  D=lcm(*range(1,K+1))
  sums=[0]
  for j in range(1,K+1):sums += [v+D//j for v in sums]
  for p in primerange(K+1,min(D*2,1000)):
    masks=[i for i,s in enumerate(sums) if i and s%p==0]
    ever=0
    for m in masks:ever|=m
    if ever!=2**K-1:continue
    for j,k in combinations(range((K+1)//2,K+1),2):
      if not any(m&(1<<(j-1)) and m&(1<<(k-1)) for m in masks):
        motifs.append((int(p),K,j,k,len(masks)))
print('motifs',len(motifs))
print('first',motifs[:20])
got=[]
for p,K,j,k,_ in motifs:
    for a in range(1,5):
        Q=p**a;M=K*Q
        if M>10**12:break
        a1=omitted(j*Q-1,M) or (omitted(j*Q+1,M) if j<K else None)
        a2=omitted(k*Q-1,M) or (omitted(k*Q+1,M) if k<K else None)
        if a1 and a2: got.append((p,K,j,k,a,M,a1,a2))
print('witnesses',len(got))
print('first',got[:15])

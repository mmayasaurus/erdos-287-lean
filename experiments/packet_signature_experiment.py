from math import lcm,isqrt
from sympy import primerange
from collections import Counter
# Exact row signature multiplicities, focusing on small cofactor rows.
for M in [1000,10000,100000,1000000]:
 a=M//3;n=0;inj=0;nontrivial=0;allunique=0;maxmulti=0;regs=Counter()
 for p in primerange(isqrt(M)+1,M+1):
  L=(a+p-1)//p;H=M//p
  k=H-L+1
  if not 2<=k<=12:continue
  D=lcm(*range(L,H+1));W=[D//c for c in range(L,H+1)]
  cnt=Counter({0:1})
  for w in W:
   nxt=Counter({(r+w)%p:v for r,v in cnt.items()})
   cnt.update(nxt)
  n+=1;mx=max(cnt.values());maxmulti=max(mx,maxmulti)
  if mx==1:inj+=1
  if cnt[0]>1:nontrivial+=1
  if cnt[0]==1:allunique+=1
  regs[k]+=1
 print(M,n,inj,nontrivial,allunique,maxmulti,dict(regs),flush=True)

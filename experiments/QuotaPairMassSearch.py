"""Search exact arithmetic for a row-support quota improving the gap-pair lower bound.
The prime-power row is mandatory if the endpoint is in it.
All results are conditional lower bounds, not new continuous exclusions."""
from fractions import Fraction as F
from math import prod
from sympy import factorint
def sharp(K,t):
    cs=list(range(K-t+1,K+1))
    return sum(prod(c for c in cs if c!=d) for d in cs)
best=[]
for b in range(10,1500):
 for p,e in factorint(b).items():
    H=int(p)**int(e); K=b//H
    if K>30:continue
    r=next((t for t in range(1,K+1) if sharp(K,t)>=p),K+1)
    if r<=1 or r>K:continue
    # Search near minimum-mass boundary; do not assume sum exactly 1.
    a0=max(2,round(b/7.389056))
    for a in range(max(2,a0-3),min(b,a0+4)):
      E=list(range(a,b,2)); D={d for d in range(a,b+1) if d%H==0}
      q=max(0,r-len(D-set(E)))
      if not q or len(D&set(E))<q:continue
      base=sum((F(1,d+1) for d in E),F(0))
      if (b-a)%2==0:base+=F(1,b)
      # Pair list includes endpoint b for odd (b-a), and singleton b otherwise.
      cost=sum(sorted(F(1,d*(d+1)) for d in D&set(E))[:q],F(0))
      if base<=1<base+cost:best.append((a,b,p,H,r,q,str(base),str(cost)))
print('quota improves past 1:',len(best))
for row in best[:8]:print(row)

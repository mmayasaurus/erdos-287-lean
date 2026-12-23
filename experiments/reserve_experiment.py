from math import gcd,lcm
from sympy import primerange
def bits(p,cs):
 mask=(1<<p)-1; b=1
 for c in cs:
  w=pow(c,-1,p); b|=((b<<w)|(b>>(p-w)))&mask
 return b.bit_count()
for P in (100,1000,10000):
 ps=list(primerange(P,2*P)); targets=[]
 for p in ps:
  q=2
  while bits(p,range((q+1)//2,q+1))<p:q+=1
  targets.append(q)
 print(P,len(ps),'q min/median/max',min(targets),sorted(targets)[len(ps)//2],max(targets))
 # artificial large cofactor K, establish exact disjoint reserves for k=3
 for p,q in zip(ps,targets):
  K=10*q*q; ds=[K//q-j for j in range(4)]
  res=[{d*u for u in range((q+1)//2,q+1)} for d in ds]
  assert all(len(res[i]&res[j])==0 for i in range(4) for j in range(i))
  # tests only when dilation is invertible; choose cofactor d modulo p nonzero
  if all(gcd(d,p)==1 for d in ds):
   for R in res:
    if any(c%p==0 for c in R):continue
    assert bits(p,R)==p
 print('disjoint-reserve checks passed')

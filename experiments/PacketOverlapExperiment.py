"""Find interacting rows whose extension count is much smaller
than their unrestricted pattern count."""
from math import lcm
from collections import Counter
best=[]
for lo in range(5,31):
 for hi in range(2*lo,min(3*lo,80)+1):
  L=lcm(*range(lo,hi+1))
  rows=[]
  for p in [2,3,5,7,11,13]:
   m=1
   while L%(m*p)==0:m*=p
   P=[d for d in range(lo,hi+1) if (L//d)%m]
   if len(P)>10 or len(P)<2:continue
   target=sum(L//d for d in P)%m
   s=[(0,0)]
   for d in P:s+=[(x|1<<d,(v+L//d)%m) for x,v in s]
   f=[x for x,v in s if v==target and not x&(x<<1)]
   if len(f)>1:rows.append((p,P,f))
  for p,P,F in rows:
   for q,Q,G in rows:
    if p==q:continue
    mask=sum(1<<d for d in set(P)&set(Q))
    if not mask:continue
    fc=Counter(x&mask for x in F);gc=Counter(x&mask for x in G)
    cap=max(gc.get(x,0) for x in fc)
    joint=sum(k*gc.get(x,0) for x,k in fc.items())
    if joint and cap and len(G)>cap:
      best.append((len(G)/cap,lo,hi,p,q,len(F),len(G),cap,joint,P,Q,F,G))
best.sort(reverse=True)
for z in best[:5]:print(z[:11],flush=True)

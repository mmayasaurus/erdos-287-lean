from fractions import Fraction
from math import gcd,lcm
from random import Random
rng=Random(287)
best=None
for M in range(80,450):
  powers=[]
  for p in range(2,M+1):
    if any(p%d==0 for d in range(2,int(p**.5)+1)):continue
    q=p
    while q<=M:powers.append(q);q*=p
  for a in range(max(2,M//8),M//2+1):
    S=set(range(a,M+1))
    while True:
      forced=set()
      for q in powers:
        row=[n for n in range((a+q-1)//q*q,M+1,q) if n in S]
        if len(row)==1:forced.add(row[0])
      if not forced:break
      S-=forced
      if a not in S or M not in S or any(x+1 not in S and x not in S for x in range(a,M)):break
    if a not in S or M not in S or any(x+1 not in S and x not in S for x in range(a,M)):continue
    v=sum((Fraction(1,d) for d in S),Fraction())
    if not best or abs(v-1)<best[0]:
      best=(abs(v-1),a,M,sorted(S))
      print('best',a,M,len(S),float(v),flush=True)
    if v<1:continue
    # Random remove compatible sites while retaining redundant support and preserving no adjacent omission.
    for j in range(3):
      T=S.copy(); w=v
      pool=list(T-{a,M});rng.shuffle(pool)
      for d in pool:
        if d-1 not in T or d+1 not in T:continue
        if any(d%q==0 and sum(n in T for n in range((a+q-1)//q*q,M+1,q))<=2 for q in powers):continue
        if abs(w-Fraction(1,d)-1)<abs(w-1):
          T.remove(d);w-=Fraction(1,d)
      if abs(w-1)<best[0]:
        best=(abs(w-1),a,M,sorted(T))
        print('best',a,M,len(T),float(w),flush=True)
  if M%20==0:
    open('supportgrid_best.txt','w').write(repr(best))
open('supportgrid_best.txt','w').write(repr(best))

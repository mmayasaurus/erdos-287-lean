from sympy import factorint,divisors
from fractions import Fraction as F
from collections import defaultdict
from itertools import combinations
from math import gcd
import random
rng=random.Random(287)
best=None
for a,M,D0 in [(150,730,7207200),(200,1000,14414400),(220,1000,14414400),(250,1000,14414400),(300,1000,14414400),(250,1200,14414400),(280,1400,43243200),(350,1600,43243200)]:
 B=M//2
 H={i for i in range(a,M+1) if max(p**k for p,k in factorint(i).items())>B}
 if a in H or M in H or any(i+1 in H for i in H):continue
 A=set(range(a,M+1))-H
 for div in divisors(D0):
  D=D0//div
  ds=[d for d in divisors(D0) if a<d<M and d%2==0 and {d-1,d,d+1}<=A]
  vals=sorted((D0//x+D0//y,x,y) for x,y in combinations(ds,2))
  bins=defaultdict(list)
  for i,(v,x,y) in enumerate(vals):
   for w,z,t in vals[i+1:i+60]:
    if (w-v)%div==0 and w>v and len({x,y,z,t})==4:bins[(w-v)//div].append(((x,y),(z,t)))
  for x,y in combinations(ds,2):
   k=D0//x-D0//y
   if k%div==0:bins[k//div].append(((y,),(x,)))
  if 1 not in bins:continue
  for j in range(10):
   span=0;used=set();chosen=[]
   while True:
    avail=[(k,u,v) for k in sorted(bins,reverse=True) if k<=span+1 for u,v in bins[k] if not used.intersection(u+v)]
    if not avail:break
    k,u,v=rng.choice(avail[:min(10,len(avail))]);span+=k;used.update(u+v);chosen.append((k,u,v))
   if len(chosen)<2:continue
   base=sum(F(1,n) for n in A)-sum(F(1,n) for _,u,v in chosen for n in u)
   free=[n for n in sorted(A-used-{a,M}) if n%2==0 and {n-1,n+1}<=A]
   if base<1 or base-sum(F(1,n) for n in free)>1:continue
   width=F(span,D)
   print('menu',a,M,D,len(chosen),span,'width',float(width),flush=True)
   for trial in range(100):
    order=free[:];rng.shuffle(order)
    mass=base;hs=[]
    for n in order:
      if mass-F(1,n)>=1:hs.append(n);mass-=F(1,n)
    if mass-1<=width:
      data=(span,D,a,M,B,chosen,sorted(H),sorted(hs),str(mass-1))
      if best is None or span>best[0]:
       best=data;print('HIT',span,D,a,M,len(chosen),len(hs),float(mass-1),flush=True);open('s/all_pole_target.txt','w').write(repr(best))
      break
print(best)

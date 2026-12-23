from math import lcm,log,ceil
from sympy import primerange
from collections import defaultdict
# exact bitset exercise for cofactor ranges near the Peng threshold
for M in (10**3,10**4,10**5,10**6):
 for c in (1.0,1.2,1.4,1.6,2.0):
  T=max(3,int(M/(c*log(M))))
  # evaluate only primes for which whole row K is below c*log M
  ps=list(map(int,primerange(T,M+1))); count=0; allbad=0; excluded=0; full=0
  # For p above sum of positive weights, skip expensive bitset.
  As={}
  for p in ps:
   K=M//p
   if K not in As:As[K]=lcm(*range(1,K+1))
   A=As[K]
   C=list(range(max(1,ceil(0.18*M/p)),K+1))
   ws=[A//j for j in C]
   count+=1
   if sum(ws)<p:full+=1; continue
   # use one "nonempty subset" residue bitset; exactly rotate mod p
   mask=(1<<p)-1
   B=0
   for w in ws:
    w%=p
    B |= ((B<<w)|(B>>(p-w)))&mask
    B |= 1<<w
   if B&1:allbad+=1
   else:full+=1
   # Count mandatory-cofactor exclusions via leave-one-out bitsets.
   if B&1:
    for i,w in enumerate(ws):
     B0=1
     for j,v in enumerate(ws):
      if j==i:continue
      v%=p
      B0|=((B0<<v)|(B0>>(p-v)))&mask
     if not (B0>>((-w)%p))&1:excluded+=1
  print(M,c,0.18,T,count,full,allbad,excluded,flush=True)

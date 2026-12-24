from math import isqrt,log2
from sympy import primerange
from collections import Counter
for M in [1000,10000,100000,1000000]:
 a=M//3
 events=Counter(); logevents=Counter()
 rows=[]
 for p in primerange(isqrt(M)+1,M+1):
  lo=((a+p-1)//p)*p;hi=(M//p)*p
  if lo>=hi:continue
  rows.append((p,lo,hi))
  events[lo]+=1;events[hi]-=1
  logevents[lo]+=log2(p);logevents[hi]-=log2(p)
 cur=mx=0;bits=mb=0;cut=0
 for x in sorted(events):
  cur+=events[x];bits+=logevents[x]
  if cur>mx:mx=cur;cut=x
  mb=max(mb,bits)
 print(M,len(rows),mx,cut,round(mb,1),flush=True)

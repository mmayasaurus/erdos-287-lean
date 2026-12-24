from math import isqrt,lcm,log2
from sympy import primerange
from collections import Counter
for M in [1000,10000,100000,1000000]:
 a=M//3; allrows=0; dead=0; unresolved=0; live=0;events=Counter();logevents=Counter()
 for p in primerange(isqrt(M)+1,M+1):
  L=(a+p-1)//p;H=M//p
  if L>=H:continue
  allrows+=1
  # exact cheap numerator bound followed by exact residue if small enough
  D=lcm(*range(L,H+1))
  W=[D//j for j in range(L,H+1)]
  if sum(W)<p:
   dead+=1;continue
  if p>250000 or len(W)>100:
   unresolved+=1
  else:
   bits=0;mask=(1<<p)-1
   for w in W:
    r=w%p
    bits|=(((bits<<r)&mask)|(bits>>(p-r)))|(1<<r)
   if bits&1==0:
    dead+=1;continue
   live+=1
  events[L*p]+=1;events[H*p]-=1
  logevents[L*p]+=log2(p);logevents[H*p]-=log2(p)
 cur=mx=0;bits=mb=0
 for x in sorted(events):
  cur+=events[x];bits+=logevents[x];mx=max(mx,cur);mb=max(mb,bits)
 print(M,allrows,dead,live,unresolved,mx,round(mb,1),flush=True)

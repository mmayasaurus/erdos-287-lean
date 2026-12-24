from math import lcm,isqrt
from sympy import primerange
from itertools import combinations
for M in [30,40,50,60]:
 a=M//3;U=list(range(a,M+1));D=lcm(*U)
 P=[p for p in primerange(a,M+1)]
 W={d:D//d for d in U}
 if len(U)>40:continue
 # counts on gap-valid omissions: exact small path DP
 P0={0:1};P1={}
 for d in U:
  Q0={k:P0.get(k,0)+P1.get(k,0) for k in P0.keys()|P1.keys()}
  Q1={k+W[d]:v for k,v in P0.items()}
  P0,P1=Q0,Q1
  if len(P0)+len(P1)>5000000:break
 else:
  counts={k:P0.get(k,0)+P1.get(k,0) for k in P0.keys()|P1.keys()}
  print(M,len(U),'paths',sum(counts.values()),'distinct sums',len(counts),'max fiber',max(counts.values()),'prime choices',len(P),flush=True)

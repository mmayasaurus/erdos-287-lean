import math
from sympy import primerange
from collections import defaultdict
for M in (10**5,10**6,10**7):
 B=int(math.log(M)*math.log(math.log(M))/3)
 label={n:p for p in primerange(M//B+1,2*M//B+1) for n in range((M//3+p-1)//p*p,M+1,p)}
 G=defaultdict(set)
 for n,p in label.items():
  q=label.get(n+1)
  if q and p!=q:G[p].add(q);G[q].add(p)
 triangles=sorted((p,q,r) for p in G for q in G[p] for r in G[p]&G[q] if p<q<r)
 used=set();t=0
 for v in triangles:
  if not used.intersection(v):used.update(v);t+=1
 m=0
 for p in sorted(G,key=lambda p:len(G[p])):
  for q in sorted(G[p],key=lambda q:len(G[q])):
   if p not in used and q not in used:used.update((p,q));m+=1;break
 used=set();pure=0
 for p in sorted(G,key=lambda p:len(G[p])):
  for q in sorted(G[p],key=lambda q:len(G[q])):
   if p not in used and q not in used:used.update((p,q));pure+=1;break
 print(M,t,m,2*t+m,pure)

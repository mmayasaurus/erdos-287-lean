import math
from sympy import primerange
from collections import defaultdict
for M in (10**4,10**5,10**6,10**7):
 B=max(2,int(math.log(M)*math.log(math.log(M))/3))
 P=list(primerange(M//B+1,2*M//B+1))
 label={}
 for p in P:
  for n in range((M//3+p-1)//p*p,M+1,p):label[n]=p
 edges=defaultdict(set); oriented=set(); directed=defaultdict(set)
 for n,p in label.items():
  q=label.get(n+1)
  if q and p!=q:
   edges[p].add(q); edges[q].add(p)
   directed[p].add(q);oriented.add((p,q))
 triangles=sum(len(edges[p]&edges[q]) for p in edges for q in edges[p] if p<q)//3
 cyc=sum(1 for p,q in oriented for r in directed[q] if (r,p) in oriented)//3
 print(M,B,len(P),len(oriented),len(edges),triangles,cyc,'height',3*B*B,'minprime',min(P),flush=True)

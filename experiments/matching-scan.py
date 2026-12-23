from sympy import primerange
from math import log
for M in (10000,100000,1000000,10000000):
 B=max(4,int(log(M)*log(log(M))/3));lo=(M+2)//3;labels={}
 for p in primerange((M+B-1)//B,2*M//B+1):
  for n in range(((lo+p-1)//p)*p,M+1,p):labels[n]=p
 pairs=[(labels[n],labels[n+1]) for n in labels if n+1 in labels]
 used=set();cnt=0
 for p,q in pairs:
  if p not in used and q not in used:
   used.update([p,q]);cnt+=1
 print(M,'pairs',len(pairs),'disjoint matching',cnt,flush=True)

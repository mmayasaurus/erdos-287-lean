# Conditional bridge to Chen's claimed density-one good primes:
# compare actual count of adjacent near-linear prime-factor hits
# with the worst-case loss to a small exceptional set.
from sympy import primerange
from math import log,ceil
for M in (10000,100000,1000000,10000000):
 B=max(4,int(log(M)*log(log(M))/3))
 lo=max(2,M//3);ps=list(primerange((M+B-1)//B,2*M//B+1))
 labels={}
 for p in ps:
  for n in range(((lo+p-1)//p)*p,M+1,p):labels.setdefault(n,p)
 pairs=[n for n in labels if n+1 in labels]
 deg={}
 for n in pairs:
  for p in (labels[n],labels[n+1]):deg[p]=deg.get(p,0)+1
 mx=max(deg.values(),default=0);lim=len(pairs)//max(1,2*B)
 ds=sorted(deg.values(),reverse=True);tot=0;k=0
 for i,d in enumerate(ds):
  if tot+d>=len(pairs):break
  tot+=d;k=i+1
 print(M,'B',B,'primes',len(ps),'pairs',len(pairs),'max empirical loss/factor',mx,'guaranteed bad budget',max(0,lim-1),'refined budget',k,flush=True)

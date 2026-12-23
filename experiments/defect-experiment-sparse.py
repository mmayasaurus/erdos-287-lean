"""Discard conflicting forced sites greedily to isolate defect pressure
from direct adjacent-zero contradiction."""
from sympy import primerange
for M in (10000,100000,1000000,10000000):
 a=8*M//10;b=9*M//10
 forced=set(primerange(a,b+1))
 forced.update(2*p for p in primerange((a+1)//2,b//2+1))
 original=len(forced);f=[]
 for x in sorted(forced):
  if not f or x>f[-1]+1:f.append(x)
 forced=set(f)
 transitions=sum(x%2!=y%2 for x,y in zip(f,f[1:]))
 INF=10**12;dp0=0;dp1=INF if a in forced else 0
 for n in range(a+1,b+1):
  if n in forced:dp0,dp1=dp1,INF
  else:dp0,dp1=dp1,min(dp0,dp1+1)
 assert transitions==min(dp0,dp1)
 print(M,'original forced',original,'nonadjacent subset',len(f),'min additional gap-one edges',min(dp0,dp1),flush=True)

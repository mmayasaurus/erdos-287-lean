"""Exact minimum number of adjacent selected pairs under forced prime and 2prime omissions.
The local test is in the upper band [.8M,.9M]. No exact reciprocal equality claimed."""
from sympy import primerange
for M in (10000,100000,1000000,10000000):
 a=8*M//10;b=9*M//10
 forced=set(primerange(a,b+1))
 forced.update(2*p for p in primerange((a+1)//2,b//2+1))
 f=sorted(forced)
 adjzero=sum(y==x+1 for x,y in zip(f,f[1:]))
 odd_even=sum(x%2!=y%2 for x,y in zip(f,f[1:]))
 if adjzero:
  print(M,'forced',len(f),'adjacent forced zeros',adjzero,'alternating transitions',odd_even,'already impossible',flush=True)
 else:
  INF=10**12;dp0=0 if a in forced else INF;dp1=INF if a in forced else 0
  for n in range(a+1,b+1):
   if n in forced: dp0,dp1=dp1,INF
   else:dp0,dp1=dp1,min(dp0,dp1+1)
  print(M,'forced',len(f),'min defects',min(dp0,dp1),'parity transitions',odd_even,flush=True)

"""Computational diagnostic: no lower-denominator assumption."""
from sympy import primerange
from math import lcm
from functools import lru_cache
@lru_cache(None)
def sums(k):
 L=lcm(*range(1,k+1));ss=[0]
 for j in range(1,k+1):ss += [x+L//j for x in ss]
 return ss[1:]
for M in [10**4,10**5,10**6]:
 lo=M//3;omit=bytearray(M+1)
 for p in primerange(M//16+1,M+1):
  k=M//p
  if all(x%p for x in sums(k)):
   for c in range(1,k+1):omit[c*p]=1
 pair=[x for x in range(lo,M) if omit[x] and omit[x+1]]
 print(M,'omitted sites in upper band',sum(omit[lo:]), 'pairs',len(pair),'last',pair[-1],'distance',M-pair[-1],flush=True)

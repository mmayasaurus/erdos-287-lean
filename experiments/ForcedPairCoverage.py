from sympy import primerange
from math import lcm,isqrt
from functools import lru_cache
@lru_cache(None)
def sums(a,b):
 L=lcm(*range(a,b+1));ss=[0]
 for k in range(a,b+1):ss += [v+L//k for v in ss]
 return ss[1:]
def compute(M,cof=16):
 lo=M//3;omit=bytearray(M+1)
 for p in primerange(max(isqrt(M)+1,M//cof),M+1):
  a=(lo+p-1)//p;b=M//p
  if b-a+1>12:continue
  if all(x%p for x in sums(a,b)):
   for k in range(a,b+1):omit[k*p]=1
 pairs=[i for i in range(lo,M) if omit[i] and omit[i+1]]
 return sum(omit),pairs
for M in [10**4,10**5,10**6]:
 n,pairs=compute(M)
 print(M,'omitted',n,'pair edges',len(pairs),'max internal spacing',max(y-x for x,y in zip(pairs,pairs[1:])),
       'last pair',pairs[-1],'distance',M-pairs[-1],flush=True)

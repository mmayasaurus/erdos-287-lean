"""Exact set of reciprocal subsum numerators for small cofactor budgets,
then compare numerator-magnitude and actual bad-prime exceptions."""
from sympy import primerange
from math import lcm
from fractions import Fraction
for Y in (8,12,16,20):
 D=lcm(*range(1,Y+1));s={0}
 for a in range(1,Y+1):s|={j+D//a for j in s}
 M=10000;P=list(primerange(M//Y+1,M+1));bad=set()
 for p in P:
  if any(n and n%p==0 for n in s):bad.add(p)
 print(Y,'distinct',len(s),'max numerator',max(s),'eligible primes',len(P),'globally bad',len(bad),'simple forced',sum(p>max(s) for p in P),'exact forced',len(P)-len(bad),flush=True)

from PacketConflictExperiment import patterns
from sympy import primerange
from math import isqrt
from fractions import Fraction as F
from collections import Counter
stats=Counter();collision=Counter()
for a in range(1000,10001,137):
 b=3*a;rows={}
 for p in primerange(isqrt(b)+1,b+1):
  lo=(a+p-1)//p;hi=b//p
  if lo>hi:continue
  P=patterns(p,lo,hi)
  if P:
   u=sum((F(1,p*j) for j in P),F());rows[p]=u;stats['packets']+=1
   stats['unit']+=u.numerator==1
   stats['unit-small']+=u.numerator==1 and u.denominator<a
 for u,n in Counter(rows.values()).items():
  if n>1:collision[n]+=1
print(stats,collision)

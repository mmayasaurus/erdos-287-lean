from fractions import Fraction as F
from sympy import primerange
from itertools import combinations
import random
rng=random.Random(287)
def try_prefix(xs,M):
 r=1-sum(F(1,d) for d in xs)
 if r<=0:return
 c=xs[-1];P=[p for p in primerange(2,M+1) if p*p>M and r.denominator%p==0]
 if len(P)<2:return
 L=[M//p*p for p in P]
 if any(d-p<=c for d,p in zip(L,P)):return
 if max(F(1,d) for d in L)>r:return
 W=sum(F(1,d) for d in L)
 if W>r:return xs,M,P,r,W
for M in range(12,220):
 for c in range(5,M-1):
  for _ in range(300):
   a=rng.randrange(2,c);xs=[a]
   while xs[-1]<c:xs.append(min(c,xs[-1]+rng.randint(1,2)))
   v=try_prefix(xs,M)
   if v:print(v);raise SystemExit
print('none')

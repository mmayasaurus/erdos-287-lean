from fractions import Fraction as F
from itertools import combinations
from sympy import primerange
import random
rng=random.Random(287)
s=0
for M in range(20,301):
 qs=[p for p in primerange(2,M+1) if p*p>M]
 for k in [2,3,4]:
  for P in list(combinations(qs[:10],k))[:250]:
   D=1
   for p in P:D*=p
   for N in range(1,min(50,D)):
    if any(N%p==0 for p in P):continue
    r=F(N,D)
    W=sum(F(1,M//p*p) for p in P)
    if r<W and all(F(1,M//p*p)<=r for p in P):
     print('individual mass passes but collective fails',M,P,str(r),str(W));s=1;break
   if s:break
  if s:break
 if s:break

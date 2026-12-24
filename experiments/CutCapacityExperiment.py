from fractions import Fraction as F
from sympy import primerange
from collections import Counter
import random
rng=random.Random(287)
s=Counter();examples=[]
for a in range(20,81,3):
 for M in range(2*a,4*a,5):
  qs=[]
  for p in primerange(2,M+1):
   if p*p>M:qs.append(p)
  for _ in range(30):
   # choose a prefix ending at a random cut
   c=rng.randrange(a,M)
   xs=[a]
   while xs[-1]<c:xs.append(min(c,xs[-1]+rng.randint(1,2)))
   r=1-sum(F(1,d) for d in xs)
   if r<=0:continue
   D=r.denominator
   active=[p for p in qs if D%p==0]
   if not active:continue
   carriers=[list(range(((c+1+p-1)//p)*p,M+1,p)) for p in active]
   if any(not L for L in carriers):s['unpaired']+=1;continue
   # pairwise products >M for primes above sqrt(M), so distinct.
   # sharper floor from largest carrier each.
   W=sum(F(1,L[-1]) for L in carriers)
   if W>r:
    s['jointfail']+=1
    if len(examples)<10:examples.append((a,c,M,xs,active,str(r),str(W)))
   else:s['pass']+=1
print(s)
for e in examples:print(e)

from fractions import Fraction as F
from sympy import factorint,isprime
import random
rng=random.Random(287)
stats={}
for a in range(3,45):
 for M in range(2*a,5*a,3):
  if isprime(M):continue
  for _ in range(100):
   c=rng.randrange(a,M);A=[a]
   while A[-1]<c:A.append(min(c,A[-1]+rng.randint(1,2)))
   r=1-sum(F(1,d) for d in A)
   if r<=0:continue
   P=[p**e for p,e in factorint(r.denominator).items()]
   L=[list(range(((c+1+q-1)//q)*q,M+1,q)) for q in P]
   if any(not x for x in L):continue
   R={x[0] for x in L if len(x)==1}|{M}
   mass=sum(F(1,d) for d in R)
   if mass>r:continue
   # Gap edges within suffix only; do not count the crossing pair.
   gap=sum(F(1,n+1) for n in range(c+1,M,2))
   if gap>r:continue
   E=[];d=c+1
   while d<M:
    if d in R or d+1 in R:d+=1
    else:E.append(d);d+=2
   cost=mass+sum(F(1,n+1) for n in E)
   if cost>r:
    print(A,M,P,sorted(R),E,str(r),str(mass),str(gap),str(cost));raise SystemExit
print('none')

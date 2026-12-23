from math import prod,lcm
from fractions import Fraction
from itertools import product
# Root a of P-P' is unique positive root (unit sum decreasing).
# Compare direct pole-product divisibility and prime-power recurrence to
# count failures; integer root tests run via exact harmonic binary search.
from sympy import factorint
def recurs(ds):
 L=lcm(*ds)
 return all(sum(d%p**e==0 for d in ds)>1 for p,e in factorint(L).items())
def pole(ds):
 return all(prod(abs(d-e) for e in ds if e!=d)%d==0 for d in ds)
counts=[0]*4
examples=[]
for n in range(2,15):
 for g in product((1,2),repeat=n-1):
  S=[0]
  for x in g:S.append(S[-1]+x)
  lo=1;hi=n+1
  while lo<hi:
   m=(lo+hi)//2
   f=sum(Fraction(1,m+d) for d in S)
   if f>1:lo=m+1
   else:hi=m
  for a in {lo,max(1,lo-1)}:
   if a<2:continue
   ds=[a+d for d in S];counts[0]+=1
   r=recurs(ds);q=pole(ds)
   counts[1]+=r;counts[2]+=q;counts[3]+=r and not q
   if q and not r and len(examples)<5:examples.append(ds)
 print(n,counts,examples,flush=True)

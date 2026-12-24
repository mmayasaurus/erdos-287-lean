from fractions import Fraction as F
from random import Random
from sympy import primerange
from itertools import permutations
rng=Random(287)
for trial in range(10000):
 M=rng.randrange(20,120);a=rng.randrange(3,M//2);b=rng.randrange(a+1,M)
 A=[a]
 while A[-1]<b:A.append(min(b,A[-1]+rng.randrange(1,3)))
 s=sum((F(1,d) for d in A),F())
 if s>=1:continue
 rows=[]
 for p in primerange(2,M+1):
  e=max(e for e in range(1,M.bit_length()+1) if p**e<=M);q=p**e
  ds=[d for d in range(b+1,M+1) if d%q==0]
  if not 2<=len(ds)<=10:continue
  P=[]
  for mask in range(1<<len(ds)):
   ss={d for i,d in enumerate(ds) if mask>>i&1}
   if (s+sum((F(1,d) for d in ss),F())).denominator%q:P.append(ss)
  if len(P)>=2:rows.append((q,set(ds),P))
 for (q,D,P),(r,E,T) in permutations(rows,2):
  O=D-set.union(*P)
  # only one forced-neighbor round in other row; seek newly forced inclusion or omission not static.
  K={d for o in O for d in (o-1,o+1) if d in E}
  if not K or K&O:continue
  U=[x for x in T if K<=x and not x&O]
  v=E-set.union(*T)
  if U:
   new=(E-set.union(*U))-v-O
   knew=set.intersection(*U)-set.intersection(*T)-K
   if new or knew:
    print(A,M,q,sorted(D),P,r,sorted(E),T,'omitted',sorted(O),'forced',sorted(K),'new omitted',sorted(new),'new retained',sorted(knew),flush=True);raise SystemExit
print('none')

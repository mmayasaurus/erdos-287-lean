"""Exact search for short cofactor rows with exactly two or few choices,
using modular masks; each fixture extends over all powers of its prime."""
from sympy import primerange
from math import lcm
from fractions import Fraction
import json
hits=[]
for p in primerange(17,2000):
 for a in range(1,13):
  for b in range(a+4,min(a+12,p)):
   D=lcm(*range(a,b+1));weights=[D//i for i in range(a,b+1)]
   # integer subset sums
   sums=[0]
   for w in weights:sums += [s+w for s in sums]
   surv=[i for i,s in enumerate(sums) if s%p==0]
   if len(surv)==2:
    pat=[a+i for i in range(b-a+1) if surv[1]>>i&1]
    lost=1-Fraction(sums[surv[1]],sum(weights))
    if lost>Fraction(1,2):hits.append((float(lost),p,a,b,pat,D,sums[surv[1]]))
hits.sort(reverse=True)
print('total',len(hits))
for r in hits[:25]:print(r)
json.dump(hits,open('UniquePatternsScan.json','w'))

"""Exact conditional switch experiments; not whole interval exclusions."""
from sympy import primerange
from fractions import Fraction
from itertools import combinations
checks=0; longest=0; samples=[]
for p in primerange(3,1000):
 for K in range(1,min(p-1,40)+1):
  for t in range(1,K+1):
   if K**(t-1)>=p:break
   for c in range(1,K-t+2):
    # all outside choices fixed. k counts crossed row carriers.
    r=[0]
    for i in range(t):r.append((r[-1]+(-1)**i*pow(c+i,-1,p))%p)
    assert len(set(r))==t+1,(p,K,t,c,r)
    checks+=1
    if t>longest:
     longest=t;samples.append((p,K,t,c,r))
print('checked conditional switch rows:',checks)
print('longest verified computational examples:',samples)
# Find an actual conditional residue collision when the sufficient bound fails.
for p in primerange(3,150):
 found=False
 for c,t in ((c,t) for c in range(1,p) for t in range(2,p-c+1)):
  r=[0]
  for i in range(t):r.append((r[-1]+(-1)**i*pow(c+i,-1,p))%p)
  if len(set(r))<len(r):
   print('outside-bound collision:',p,c,t,r)
   found=True;break
 if found:break

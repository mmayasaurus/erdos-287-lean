"""Exact modulo-p^3 tests of structured adjacent flips, fixed outside mass."""
from itertools import combinations
from math import gcd
from sympy import primerange
tested=0; coll=0; example=None
for p in primerange(11,400):
 for k in range(2,8):
  T=k-1
  if k*T*T>=p:continue
  mod=p**3
  for A in range(1,min(p-1,8)):
   u,v=pow(A,-1,mod),pow(A+1,-1,mod)
   if any(gcd(c,p)!=1 for c in (u-v,v*v-u*u,u**3-v**3)):continue
   w=[(pow(A+p*t,-1,mod)-pow(A+p*t+1,-1,mod))%mod for t in range(k)]
   seen={}
   for bits in range(1<<k):
    ts=tuple(t for t in range(k) if bits>>t&1)
    mass=sum(w[t] for t in ts)%mod
    moments=(len(ts),sum(ts),sum(t*t for t in ts))
    if mass in seen:
     coll+=1
     assert seen[mass]==moments
     if example is None:example=(p,k,A,mass,moments)
    seen[mass]=moments
    tested+=1
print('tested masks:',tested,'equal residue collisions:',coll,'first:',example)

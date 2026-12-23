"""Exact maximum mass by residue, with optional forced inclusion.
Uses O(p*k) updates and O(p) states, rather than 2^k subsets."""
from math import lcm
from itertools import product
from fractions import Fraction
from time import perf_counter
def cond(p,js,req=()):
 D=lcm(*js);weights=[D//j for j in js]; req=set(req)
 T={0:0}
 for j,w in zip(js,weights):
  B={} if j in req else T.copy()
  for r,v in T.items():
   t=(r+w)%p
   B[t]=max(B.get(t,-1),v+w)
  T=B
 return D,T.get(0,-1)
def brute(p,js,req):
 D=lcm(*js);r=0
 for bits in product((0,1),repeat=len(js)):
  if any(j in req and not bit for j,bit in zip(js,bits)):continue
  v=sum(D//j*bit for j,bit in zip(js,bits))
  if v%p==0:r=max(r,v)
 return D,r
if __name__=='__main__':
 for p,k in [(31,8),(449,36),(1409,48),(5003,64)]:
  js=list(range(1,k+1)); t=perf_counter()
  D,U=cond(p,js)
  forced=[cond(p,js,[j])[1] for j in js]
  print(p,k,'baseMax',U,'forced shrink',sum(0<=v<U for v in forced),'impossible',sum(v<0 for v in forced),'sec',round(perf_counter()-t,4),flush=True)
  if k<12:
   for j in js:
    d,m=brute(p,js,[j]);assert forced[j-1]==m or (m==0 and forced[j-1]==-1)

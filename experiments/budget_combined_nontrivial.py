from fractions import Fraction as Q
from math import comb
from sympy import primerange
def walk(a,b,n,budget):
 f=[min(a+2*i,b-(n-1-i)) for i in range(n)]
 def go(i,prev,slack,path):
  if i==len(f):
   if prev==b:yield path
   return
  for x in (prev+1,prev+2):
   if 0<=f[i]-x<=slack:yield from go(i+1,x,slack-f[i]+x,path+(x,))
 return list(go(1,a,budget,(a,)))
for a in range(15,85):
 for b in range(2*a,min(8*a,500)+1):
  low=(b-a+1)//2+1;hi=b-a+1
  def mass(n,u=False):
   return sum(1/(max(a+i,b-2*(n-1-i)) if u else min(a+2*i,b-(n-1-i))) for i in range(n))
  if mass(low)>1 or mass(hi)<1:continue
  l,r=low,hi
  while l<r:
   m=(l+r+1)//2
   if mass(m)<=1:l=m
   else:r=m-1
  n=l
  m=sum(Q(1,min(a+2*i,b-(n-1-i))) for i in range(n))
  z=int((1-m)*(b-1)*(b-2))
  if not 5<=z<=18 or comb(n-1,b-a-(n-1))<10**10:continue
  paths=walk(a,b,n,z)
  if len(paths)<20:continue
  for p in primerange(3,min(100,b+1)):
   H=p
   while H*p<=b:H*=p
   W={d:pow(d//H,-1,p) for d in range((a+H-1)//H*H,b+1,H)}
   C=[x for x in paths if sum(W.get(d,0) for d in x)%p==0]
   if len(C)==0 and len(W)>=3 and a not in W and b not in W:
    from itertools import combinations
    V=[r for k in range(len(W)+1) for r in combinations(W,k) if sum(W[d] for d in r)%p==0]
    if set().union(*map(set,V))!=set(W):continue
    # Check unrestricted cardinality residue is feasible using 2-state bitset.
    x=[0]*p;y=[0]*p;x[W.get(a,0)]=2
    for d in range(a+1,b+1):
     w=W.get(d,0);x,y=[(x[(r-w)%p]|y[(r-w)%p])<<1 for r in range(p)],x if d!=b else [0]*p
    if x[0]>>n&1:
     print('HIT',a,b,n,z,len(paths),p,H,comb(n-1,b-a-(n-1)),flush=True);quit()
 if a%10==0:print('progress',a,flush=True)

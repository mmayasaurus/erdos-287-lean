from fractions import Fraction as Q
from math import comb
from sympy import primerange
from functools import lru_cache

def dp(a,b,n,budget,p,H):
 f=[min(a+2*i,b-(n-1-i)) for i in range(n)]
 W={d:pow(d//H,-1,p) for d in range((a+H-1)//H*H,b+1,H)}
 x={(a,0):1<<W.get(a,0)}
 mask=(1<<p)-1
 for z in f[1:]:
  y={}
  for (prev,k),bits in x.items():
   for d in (prev+1,prev+2):
    j=k+z-d
    if d>z or j>budget:continue
    w=W.get(d,0)
    rot=((bits<<w)|(bits>>(p-w)))&mask
    y[(d,j)]=y.get((d,j),0)|rot
  x=y
 return any(bits&1 for (d,k),bits in x.items() if d==b),len(x)
def countpaths(a,b,n,budget):
 f=[min(a+2*i,b-(n-1-i)) for i in range(n)]
 x={(a,0):1}
 for z in f[1:]:
  y={}
  for (prev,k),cnt in x.items():
   for d in (prev+1,prev+2):
    j=k+z-d
    if d>z or j>budget:continue
    y[(d,j)]=y.get((d,j),0)+cnt
  x=y
 return sum(v for (d,k),v in x.items() if d==b)

for a in range(50,100):
 for b in range(2*a,min(8*a,600)+1):
  lo=(b-a+1)//2+1;hi=b-a+1
  def mass(n):return sum(1/min(a+2*i,b-(n-1-i)) for i in range(n))
  if mass(lo)>1 or mass(hi)<1:continue
  l,r=lo,hi
  while l<r:
   m=(l+r+1)//2
   if mass(m)<=1:l=m
   else:r=m-1
  n=l
  m=sum(Q(1,min(a+2*i,b-(n-1-i))) for i in range(n))
  z=int((1-m)*(b-1)*(b-2))
  if not 50<=z<=120:continue
  ct=countpaths(a,b,n,z)
  if ct<1000000:continue
  for p in primerange(3,min(100,b+1)):
   H=p
   while H*p<=b:H*=p
   W={d:pow(d//H,-1,p) for d in range((a+H-1)//H*H,b+1,H)}
   if not 3<=len(W)<=12 or a in W or b in W:continue
   from itertools import combinations
   V=[r for k in range(len(W)+1) for r in combinations(W,k) if sum(W[d] for d in r)%p==0]
   if set().union(*map(set,V))!=set(W):continue
   ans,states=dp(a,b,n,z,p,H)
   if not ans:
    print('HIT',a,b,n,z,ct,p,H,comb(n-1,b-a-(n-1)),flush=True);quit()
 if a%10==0:print('progress',a,flush=True)

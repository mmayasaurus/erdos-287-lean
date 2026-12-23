# Fermat indicator on the count of target witnesses. Compute truncated
# exponential generating function coefficients modulo p exactly.
import math
from sympy import primerange
def moments(p,ws,target):
 # m[j]=sum_s (sum weights)^j over subsets, modulo p
 m=[1]+[0]*(p-1)
 for w in ws:
  wp=[pow(w,j,p) for j in range(p)]
  m=[(m[j]+sum(math.comb(j,k)*wp[j-k]*m[k] for k in range(j+1)))%p for j in range(p)]
 n=(pow(2,len(ws),p)-sum(math.comb(p-1,k)*pow(-target,p-1-k,p)*m[k] for k in range(p)))%p
 return n
def exact(p,ws,target):
 n=[0]*p;n[0]=1
 for w in ws:n=[n[r]+n[(r-w)%p] for r in range(p)]
 return n[target%p]
trials=missing=zero_mult=0
for p in primerange(3,80):
 for K in range(2,min(p,12)):
  ws=[pow(i,-1,p) for i in range(1,K+1)]
  for target in (0,1,p-1):
   n=exact(p,ws,target);m=moments(p,ws,target)
   assert m==n%p
   trials+=1;missing+=n==0;zero_mult+=n>0 and m==0
print(trials,missing,zero_mult)

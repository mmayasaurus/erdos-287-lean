# Explore target-aware cancellation; real signed sum for uniform bits.
# Floating-point calculations discover patterns, exact bitset count verifies them.
from math import cos,sin,pi
from sympy import primerange
import cmath
trials=0;good=0;bad=0;unsignedfails=0;strongneg=0
for p in primerange(43,400):
 for K in range(4,min(20,p)):
  ws=[pow(c,-1,p) for c in range((K+1)//2,K+1)]
  vals=[]
  for k in range(1,(p+1)//2):
   v=1
   for w in ws:v*=(1+cmath.exp(2j*pi*k*w/p))/2
   vals.append(v)
  absbound=2*sum(abs(v) for v in vals)
  counts=[0]*p;counts[0]=1
  for w in ws:counts=[counts[r]+counts[(r-w)%p] for r in range(p)]
  for t in (0,1,p-1):
   terms=[(v*cmath.exp(-2j*pi*(k+1)*t/p)).real for k,v in enumerate(vals)]
   n=(1+2*sum(terms))*2**len(ws)/p
   assert abs(n-counts[t])<1e-5
   trials+=1
   if counts[t]>0:
    good+=1
    if absbound>=1:
     unsignedfails+=1
     if -2*sum(min(v,0) for v in terms)<1-1e-10:strongneg+=1
   else:bad+=1
print(trials,good,bad,'unsigned fails on feasible',unsignedfails,'negative part certifies',strongneg)

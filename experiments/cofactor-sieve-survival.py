# Check all primitive cofactor pairs a,b≤K with aq+1=bp. Compare
# independent small-prime sieve survival against observed exact pair counts.
from math import gcd
from sympy import primerange
P=[int(p) for p in primerange(2,100)]
for K in [2,4,8,16,32,64]:
 pairs=[]
 for a in range(1,K+1):
  for b in range(a+1,K+1):
   if gcd(a,b)!=1:continue
   p0=(-pow(a,-1,b))%b
   q0=(a*p0+1)//b
   weight=1.0
   for q in P:
    bad={t for t in range(q) if (p0+b*t)%q==0 or (q0+a*t)%q==0}
    weight*= (1-len(bad)/q)/(1-1/q)**2
   if weight>0:pairs.append((a,b,weight))
 print(K,len(pairs),max((x[2] for x in pairs),default=0),sum(x[2]/max(x[:2]) for x in pairs))

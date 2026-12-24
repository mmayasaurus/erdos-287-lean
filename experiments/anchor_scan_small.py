from math import lcm,isqrt
from fractions import Fraction as F
from sympy import primerange
from collections import Counter
import json
stats=Counter();hits=[]
# Focus near exp(2) ratio. A real arithmetic forced omission can
# only be claimed if its full maximal-prime-power row budget forces it.
for a in range(5,301):
 for b in range(5*a, min(8*a,2500)+1,max(1,a//30)):
  Z=set()
  for p in [2,3,5,7,11,13,17,19,23,29,31]:
   h=p
   while h*p<=b:h*=p
   while h>0:
    lo=(a+h-1)//h;hi=b//h
    if lo<=hi and hi-lo<=18:
     A=lcm(*range(lo,hi+1))
     if A%p!=0 and sum(A//j for j in range(lo,hi+1))<p:
      Z.update(h*j for j in range(lo,hi+1))
    # only top prime power generally justified
    break
  if a in Z or b in Z or any(d+1 in Z for d in Z):stats['easy']+=1;continue
  if not Z:stats['no omissions']+=1;continue
  R=sorted({a,b}|{d+e for d in Z for e in [-1,1] if a<=d+e<=b})
  J=[]
  for l,r in zip(R,R[1:]):J.extend(range(l,r,2))
  J.append(b)
  # exact mass
  if sum(1/d for d in J)<=1:stats['pass']+=1;continue
  mass=sum((F(1,d) for d in J),F())
  base=sum((F(1,d) for d in range(a,b,2)),F())+F(1,b)
  if base<=1<mass:
   hits.append(dict(a=a,b=b,Z=sorted(Z),R=R,mass=str(mass),base=str(base)))
   print('HIT',a,b,len(Z),float(base),float(mass),flush=True)
  else:stats['unchanged']+=1
 if a%50==0:print(a,stats,'hits',len(hits),flush=True)
json.dump(hits,open('anchor_scan.json','w'));print(stats,'hits',len(hits))

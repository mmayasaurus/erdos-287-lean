from fractions import Fraction as F
from math import lcm,isqrt
from sympy import primerange
from PacketConflictExperiment import patterns
from collections import Counter
# Across intervals, use exact triggered packet mass, compare with
# the sum of forcing neighbor sites alone, no extra omissions.
stats=Counter();best=(F(0),None);near=[]
for a in range(80,1801,29):
 for b in range(round(2.2*a),round(3.1*a),max(1,a//12)):
  rows=[];zero=set()
  for p in primerange(isqrt(b)+1,b+1):
   lo=(a+p-1)//p;hi=b//p
   if lo>hi:continue
   P=patterns(p,lo,hi)
   if P is None:continue
   rows.append({p*j for j in P})
   zero|={p*j for j in range(lo,hi+1) if j not in P}
  for p in [2,3,5,7]:
   q=p
   while q<=b:
    L=set(range((a+q-1)//q*q,b+1,q))
    if len(L)==1:zero|=L
    q*=p
  if any(d+1 in zero for d in zero):stats['direct']+=1;continue
  R={d+e for d in zero for e in [-1,1] if a<=d+e<=b}
  S=set().union(*(r for r in rows if R&r))
  v=sum((F(1,d) for d in S-R),F())
  stats['tests']+=1
  if v>best[0]:best=(v,(a,b,len(S),len(S-R),sum((F(1,d) for d in S),F())));print('BEST',best,flush=True)
print(stats,best)

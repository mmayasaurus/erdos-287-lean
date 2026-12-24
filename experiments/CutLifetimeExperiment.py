"""Exact p-adic cut lifetimes along dense intervals. At each selected
prefix, if p^e divides its reduced denominator, it persists until
the next selected carrier. Count required future carriers and
compare to independent endpoint recurrence. No claim of sufficiency."""
from fractions import Fraction as F
from sympy import primerange
from collections import Counter
import random,math
def profile(xs):
 U=xs[-1];A=F(0);states=[];qs=[]
 for p in primerange(2,U+1):
  q=p
  while q<=U:qs.append(q);q*=p
 future={q:sum(d%q==0 for d in xs) for q in qs}
 peak=Counter();life=Counter();must=set();ever={}
 for i,d in enumerate(xs):
  for q in qs:
   if d%q==0:future[q]-=1
  A+=F(1,d)
  active=[q for q in qs if A.denominator%q==0]
  peak[len(active)]+=1
  for q in active:
   if future[q]==1:
    must.add(next(t for t in xs[i+1:] if t%q==0))
   if q not in ever:ever[q]=i
  expired=set(ever)-set(active)
  for q in expired:life[i-ever.pop(q)]+=1
  states.append(len(active))
 return max(states),len(must),max(life,default=0),sum(future[q]==0 for q in active)
rng=random.Random(287)
for a,b in [(100,270),(200,540),(300,810)]:
 best=[]
 for _ in range(12):
  xs=[a]
  while xs[-1]<b:xs.append(min(b,xs[-1]+rng.randint(1,2)))
  best.append(profile(xs))
 print(a,b,'max active',max(x[0] for x in best),'max mandatory future sites',max(x[1] for x in best),'longest closed lifetime',max(x[2] for x in best),'minimum unresolved final levels',min(x[3] for x in best))

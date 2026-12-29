from fractions import Fraction
from math import gcd
from collections import defaultdict
from sympy import divisors,factorint
# exact common denominator D; seek positive balanced packets with
# small integer increment relative to D, then use them as mixed-radix seeds
best=None
for D in [720720,1441440,2162160,4324320,7207200,10810800,14414400]:
 for a,M,B in [(100,730,650)]:
  blocked={i for i in range(a,M+1) if max(p**k for p,k in factorint(i).items())>B}
  if a in blocked or M in blocked or any(i+1 in blocked for i in blocked):continue
  ds=[d for d in divisors(D) if a<d<M and d%2==0 and not {d-1,d,d+1}&blocked]
  # all two-pair near equal sums, including re-paired opposite switches.
  # use two-subsets of denominators with near identical reciprocal sums
  opts=sorted((D//x+D//y,x,y) for j,x in enumerate(ds) for y in ds[j+1:])
  packets=[]
  for i,(v,x,y) in enumerate(opts):
   for w,z,t in opts[i+1:i+25]:
    if w-v>300:break
    if w>v and len({x,y,z,t})==4:packets.append((w-v,(x,y),(z,t)))
  # also single switches
  packets.extend((D//x-D//y,(y,),(x,)) for i,x in enumerate(ds) for y in ds[i+1:])
  packets.sort()
  for g in [1,2,3,5,6,10,12,15,30]:
   used=set();span=0;chosen=[]
   for d,xs,ys in packets:
    if d%g:continue
    d//=g
    if d>span+1:break
    if used.intersection(xs+ys):continue
    chosen.append((d,xs,ys));used.update(xs+ys);span+=d
   if chosen and (best is None or (D//g,span)>(best[0],best[1])):
    best=(D//g,span,D,g,a,M,B,chosen)
print(best)

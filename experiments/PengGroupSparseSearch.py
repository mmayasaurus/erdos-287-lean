"""Construct complete cross edges among two ordered groups, both of
size r, from common divisor-neighbor intersections. No requirement
within groups. Record feasible same-level repetitions; small-scale
exploration only."""
from itertools import combinations
from math import lcm
from collections import Counter
H=600
N={a:set(b for b in range(a+1,min(H,2*a)+1) if a%(b-a)==0) for a in range(1,H+1)}
best={}
for a in range(1,H+1):
 for b in range(a+1,H+1):
  if (a&-a)!=(b&-b):continue
  T=N[a]&N[b]
  if len(T)<2:continue
  for c,d in combinations(sorted(T),2):
   if (c&-c)!=(d&-d):continue
   D=lcm(a,b,c,d)
   if 2 not in best or (d,D)<best[2][:2]:best[2]=(d,D,(a,b,c,d))
  if len(T)>=3:
   # choose third label in first group with same level and at least 3
   for c in range(b+1,max(T)):
    if c&-c!=a&-a:continue
    R=sorted(T&N[c])
    if len(R)<3:continue
    for x,y,z in combinations(R,3):
     D=lcm(a,b,c,x,y,z)
     if 3 not in best or (z,D)<best[3][:2]:best[3]=(z,D,(a,b,c,x,y,z))
print(best)

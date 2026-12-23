from sympy import primerange
from collections import Counter
import math
stats=Counter()
for p in primerange(31,400):
 for k in range(5,16):
  vals=[pow(j,-1,p) for j in range(1,k+1)]
  D=math.lcm(*range(1,k+1));arr=[(0,0,0)]
  for j,v in enumerate(vals,1):arr += [((r+v)%p,s+1,m+D//j) for r,s,m in arr]
  by={}
  for r,s,m in arr:
   if r==0:by.setdefault(s,[]).append(m)
  if len(by)<=2:continue
  stats['rows']+=1
  for s,ms in by.items():
   if not s:continue
   stats['size_classes']+=1
   naive_min=sum(D//j for j in range(k-s+1,k+1));naive_max=sum(D//j for j in range(1,s+1))
   if min(ms)>naive_min or max(ms)<naive_max:stats['tightened']+=1
   if min(ms)==max(ms):stats['singleton_mass']+=1
print(dict(stats))

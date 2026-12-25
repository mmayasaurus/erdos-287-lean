from implication_scan import *
import random
rng=random.Random(287436)
ps=primes(12000)
survive=0
for a in range(1000,4000,137):
 for ratio in [2.72,3.0,3.4,4.0,5.0,6.0]:
  b=int(a*ratio)
  if b>12000:continue
  c=check(a,b,ps)
  if c is not None:
   survive+=1
   if c:
    i,U,V,rs,F=c
    print('HIT',a,b,i,'paths',U,V,'forced',len(F),flush=True)
    import json;json.dump(dict(a=a,b=b,i=i,U=U,V=V,rs=rs,F=F),open('s/implication_hit_hard.json','w'));raise SystemExit
   print('survive',a,b,flush=True)
print('unary survivors',survive,'no pair implication contradiction',flush=True)

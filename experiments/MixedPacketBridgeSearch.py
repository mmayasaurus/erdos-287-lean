from sympy import divisors, factorint
from collections import defaultdict
import random
# search disjoint packets with exact grid increment, start with fine
# signed packet choices then combine larger pair/packet weights.
best=None
for a,M,B in [(100,730,650),(150,1050,900),(200,1400,1200)]:
 blocked={i for i in range(a,M+1) if max(p**k for p,k in factorint(i).items())>B}
 if a in blocked or M in blocked or any(i+1 in blocked for i in blocked):continue
 for D in [14414400,7207200,10810800,43243200,21621600,4324320]:
  ds=[d for d in divisors(D) if a<d<M and d%2==0 and not {d-1,d,d+1}&blocked and d<=B]
  opts=sorted((D//x+D//y,x,y) for j,x in enumerate(ds) for y in ds[j+1:])
  buckets=defaultdict(list)
  for i,(v,x,y) in enumerate(opts):
   for w,z,t in opts[i+1:i+50]:
    if w-v>50000:break
    if w>v and len({x,y,z,t})==4:
     buckets[w-v].append(((x,y),(z,t)))
  for i,x in enumerate(ds):
   for y in ds[i+1:]:
    buckets[D//x-D//y].append(((y,),(x,)))
  keys=sorted(buckets)
  if 1 not in buckets:continue
  rng=random.Random(287)
  for trial in range(35):
   used=set();span=0;chosen=[]
   ordered=keys if trial==0 else None
   if ordered is not None:
    for d in ordered:
     if d>span+1:break
     for xs,ys in buckets[d]:
      if not used.intersection(xs+ys):
       chosen.append((d,xs,ys));used.update(xs+ys);span+=d
   else:
    while True:
     eligible=[d for d in keys if d<=span+1]
     if not eligible:break
     eligible.sort(reverse=True)
     kmax=min(len(eligible),max(3,len(eligible)//4))
     rng.shuffle(eligible[:kmax])
     found=False
     # random order within top half or all when small
     cand=eligible[:max(1,len(eligible)//2)]
     rng.shuffle(cand);cand+=eligible[len(cand):]
     for d in cand:
      avail=[(x,y) for x,y in buckets[d] if not used.intersection(x+y)]
      if not avail:continue
      xs,ys=rng.choice(avail)
      chosen.append((d,xs,ys));used.update(xs+ys);span+=d;found=True;break
     if not found:break
   # prefers actual coarse single-pair steps included after fine seeds
   cross=[d for d,x,y in chosen if len(x)==1 and d* M*M>D]
   if cross and (best is None or (D,span)>(best[1],best[2])):
    best=(span/D,D,span,a,M,B,chosen,sorted(blocked))
    print('improved',best[:6],len(chosen),flush=True)
    open('s/bridge_fine.txt','w').write(repr(best))
print(best)

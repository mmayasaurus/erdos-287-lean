from sympy import divisors,factorint
from fractions import Fraction
from collections import defaultdict
import random,math
# use endpoints in interior regime; choose high cutoff near top
# and build packets based on actual surviving denominator geometry.
best=None
for a,M,B in [(180,730,650),(200,730,650),(250,730,650),(150,700,600),(150,730,650),(180,700,600)]:
 blocked={i for i in range(a,M+1) if max(p**k for p,k in factorint(i).items())>B}
 if a in blocked or M in blocked or any(i+1 in blocked for i in blocked):continue
 A=set(range(a,M+1))-blocked
 for D in [1441440,7207200,14414400,21621600,43243200,86486400]:
  ds=[d for d in divisors(D) if a<d<M and d%2==0 and not {d-1,d,d+1}&blocked and d<=B]
  opts=sorted((D//x+D//y,x,y) for i,x in enumerate(ds) for y in ds[i+1:])
  bins=defaultdict(list)
  for i,(v,x,y) in enumerate(opts):
   for w,z,t in opts[i+1:i+70]:
    if w-v>50000:break
    if w>v and len({x,y,z,t})==4:bins[w-v].append(((x,y),(z,t)))
  for i,x in enumerate(ds):
   for y in ds[i+1:]:bins[D//x-D//y].append(((y,),(x,)))
  keys=sorted(bins)
  if 1 not in bins:continue
  rng=random.Random(287)
  for trial in range(35):
   used=set();span=0;chosen=[]
   while True:
    elig=[d for d in keys if d<=span+1]
    if not elig:break
    elig.sort(reverse=True)
    cand=elig[:max(1,len(elig)//2)]
    rng.shuffle(cand);cand+=elig[len(cand):]
    found=False
    for d in cand:
     avail=[(u,v) for u,v in bins[d] if not used.intersection(u+v)]
     if not avail:continue
     u,v=rng.choice(avail)
     chosen.append((d,u,v));used.update(u+v);span+=d;found=True;break
    if not found:break
   if len(chosen)<4:continue
   base=sum(Fraction(1,n) for n in A)-sum(Fraction(1,n) for _,u,v in chosen for n in u)
   free=A-used-{x for d in used for x in [d-1,d+1]}-{a,M}
   # use even or odd free sites independently to bracket.
   for parity in [0,1]:
    F=[n for n in free if n%2==parity and {n-1,n+1}<=A]
    # greedily subtract until target is bracketed above
    hs=[];mass=base
    for n in sorted(F,reverse=True):
     if mass-Fraction(1,n)>=1:hs.append(n);mass-=Fraction(1,n)
    if 1<=mass<=1+Fraction(span,D):
     if best is None or (span,D)>(best[0],best[1]):
      best=(span,D,a,M,B,chosen,sorted(blocked),sorted(hs),str(mass-1))
      print('improved',span,D,a,M,B,len(chosen),len(hs),float(mass-1), 'grid?', ((mass-1)*D).denominator==1,flush=True)
      open('s/target_small.txt','w').write(repr(best))
print(best)

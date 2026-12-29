import ast,random
from sympy import divisors
from fractions import Fraction as F
from itertools import combinations
from collections import defaultdict
span,D,a,M,B,c,H,O,res=ast.literal_eval(open('restore/sources/LargePoleGridSnapshot.txt').read())
bad={557,563,569,587,613,643,647,677,709,739,751,773,787,541,571,599,617,631,673,769}
# Original omissions all odd except high powers; all bad primes have second multiple already excluded
P={n for _,u,v in c for n in u+v}
H2=set(H)|bad|{2*p for p in bad}
print('all forced omissions adjacent',[(n,n+1) for n in H2 if n+1 in H2],flush=True)
A=set(range(a,M+1))-H2
# Some lower prime doubles are adjacent to high prime omissions: those are absolute obstructions;
# for repair-grid construction remove first carriers only where doubles can also remain omitted.
bad2={541,571,599,617,631,673,769}
print('new two carrier obstruction',[(p,2*p, q) for p in bad2 for q in [2*p-1,2*p+1] if q in H],flush=True)
# restrict to non-conflicting primes first
good={p for p in bad if not {2*p-1,2*p+1}&set(H)}
H2=set(H)|good|{2*p for p in good}
print('good',sorted(good), 'adjacent',[(n,n+1) for n in H2 if n+1 in H2],flush=True)
if any(n+1 in H2 for n in H2):raise SystemExit
A=set(range(a,M+1))-H2
rng=random.Random(287)
best=None
for D0 in [3326400,43243200,14414400,4324320,28828800,86486400]:
 ds=[d for d in divisors(D0) if a<d<M and d%2==0 and {d-1,d,d+1}<=A]
 vals=sorted((D0//x+D0//y,x,y) for x,y in combinations(ds,2))
 raw=defaultdict(list)
 for i,(v,x,y) in enumerate(vals):
  for w,z,t in vals[i+1:i+100]:
   if w>v and len({x,y,z,t})==4:raw[w-v].append(((x,y),(z,t)))
 for x,y in combinations(ds,2):raw[D0//x-D0//y].append(((y,),(x,)))
 for div in divisors(D0):
  if div not in raw:continue
  bins={k//div:v for k,v in raw.items() if k%div==0};D=D0//div
  for trial in range(15):
   used=set();chosen=[];s=0
   # prioritize preserving old packets when compatible with current grid.
   while True:
    elig=[(k,u,v) for k in sorted(bins,reverse=True) if k<=s+1 for u,v in bins[k] if not used.intersection(u+v)]
    if not elig:break
    k,u,v=rng.choice(elig[:min(len(elig),12)])
    chosen.append((k,u,v));s+=k;used.update(u+v)
   if s<500:continue
   mass=sum(F(1,n) for n in A)-sum(F(1,n) for _,u,v in chosen for n in u)
   if mass<1:continue
   free=[n for n in sorted(A-used-{a,M}) if n%2==0 and {n-1,n+1}<=A]
   if mass-sum(F(1,n) for n in free)>1:continue
   for _ in range(25):
    O=[];r=mass-1;order=free[:];rng.shuffle(order)
    for n in order:
     if r>=F(1,n):O.append(n);r-=F(1,n)
    if 0<=r<=F(s,D):
     data=(s,D,a,M,B,chosen,sorted(H2),sorted(O),str(r),sorted(good))
     if best is None or s>best[0]:
      best=data;print('HIT',s,D,len(chosen),float(r),flush=True);open('s/rebuild_selected.txt','w').write(repr(best))
     break
print('done',best)

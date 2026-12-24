from fractions import Fraction as F
from random import Random
from math import lcm,isqrt
from sympy import primerange
rng=Random(287)
for trial in range(60000):
 M=rng.randrange(30,100);a=rng.randrange(max(2,M//5),max(3,M//2));b=rng.randrange(a+1,M)
 A=[a]
 while A[-1]<b:A.append(min(b,A[-1]+rng.randrange(1,3)))
 s=sum((F(1,d) for d in A),F())
 if s>=1:continue
 D=lcm(*A,*range(b+1,M+1))
 Q=[(p,max(e for e in range(1,M.bit_length()+1) if p**e<=M)) for p in primerange(2,M+1)]
 rows=[]
 for p,e in Q:
  q=p**e;ds=[d for d in range(b+1,M+1) if d%q==0]
  if len(ds)>12:continue
  P=[]
  for mask in range(1<<len(ds)):
   ss={d for i,d in enumerate(ds) if mask>>i&1}
   if (s+sum((F(1,d) for d in ss),F())).denominator%q:P.append(ss)
  if not P:continue
  if len(ds)>=2:rows.append((q,set(ds),P))
 else:
  keep=set();omit=set();trace=[]
  def scan():
   for q,ds,P in rows:
    R=[x for x in P if not x&omit and keep&ds<=x]
    if not R:return ('row_conflict',q)
    k=set.intersection(*R);o=ds-set.union(*R)
    if k-keep or o-omit:
     trace.append((q,sorted(k-keep),sorted(o-omit)))
    keep.update(k);omit.update(o)
   return None
  for rounds in range(5):
   prev=(len(keep),len(omit));conf=scan()
   if conf or keep&omit:
    if rounds>=2 and conf and not keep&omit and len(trace)>=4:
     print('A',A,'M',M,'rounds',rounds,'conflict',conf,'trace',trace,flush=True)
     raise SystemExit
    break
   new={x for d in omit for x in (d-1,d+1) if b<x<=M}
   if new-keep:trace.append(('gap',sorted(new-keep),[]))
   keep.update(new)
   if keep&omit:break
   if prev==(len(keep),len(omit)):break
print('none')

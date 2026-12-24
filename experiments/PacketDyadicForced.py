"""Counterfactual supports under exact path mod 2^h and two-pattern rows:
collect packet switches ruled out by a coupled path check even when
the unconstrained gap-only path allows the switch."""
from PacketConflictExperiment import patterns
from math import isqrt
from sympy import primerange
from collections import Counter
def check(a,b):
 P=1<<(b.bit_length()-1);W=[]
 for d in range(a,b+1):
  h=d&-d;W.append((P//h)*pow(d//h,-1,P)%P)
 mask=(1<<P)-1
 def path(fixed,mass=True):
  inc=1;exc=0
  for d,w in zip(range(a,b+1),W):
   C=inc|exc
   inc,exc=(((C<<w)|(C>>(P-w)))&mask if mass else C) if fixed.get(d,1)!=0 else 0,inc if fixed.get(d,0)!=1 else 0
   if not inc|exc:return False
  return bool((inc|exc)&1)
 rows=[];zero={}
 for p in primerange(isqrt(b)+1,b+1):
  lo=(a+p-1)//p;hi=b//p
  if lo>hi:continue
  pat=patterns(p,lo,hi)
  if pat is not None:
   rows.append((p,[p*j for j in pat]))
   zero.update({p*j:0 for j in range(lo,hi+1) if j not in pat})
 if not rows or len(rows)>14:return
 possible=[0]*len(rows);exact=[0]*len(rows)
 for t in range(1<<len(rows)):
  f=dict(zero)
  for i,(_,ds) in enumerate(rows):f.update({d:(t>>i)&1 for d in ds})
  if not path(f,False):continue
  for i in range(len(rows)):possible[i]|=1<<((t>>i)&1)
  if path(f):
   for i in range(len(rows)):exact[i]|=1<<((t>>i)&1)
  if all(x==3 for x in exact):break
 return [(p,possible[i],exact[i],ds) for i,(p,ds) in enumerate(rows) if possible[i]!=exact[i]]
stats=Counter()
for a in range(60,901,17):
 for b in range(round(2.2*a),round(3.1*a),max(1,a//15)):
  z=check(a,b);stats['intervals']+=1
  if z:
   stats['hit']+=1;print(a,b,z,flush=True)
print(stats)

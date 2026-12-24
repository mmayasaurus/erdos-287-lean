"""Exact necessary Boolean-domain propagation. A variable is a binary
packet of sites or a single denominator. Gap clauses require at least
one endpoint selected; mod 2^h and other prime powers use exact
bitset support for each Boolean value. No claim of sufficiency."""
from PacketConflictExperiment import patterns
from sympy import primerange
from math import lcm,isqrt
from fractions import Fraction as F
from collections import Counter
import sys
def build(a,b,packets,emptyrows,endpoints):
 rows=[];site={};zero=set()
 for p in primerange(isqrt(b)+1,b+1):
  lo=(a+p-1)//p;hi=b//p
  if lo>hi or hi-lo>=17:continue
  P=patterns(p,lo,hi)
  if packets and P is not None:
   j=len(rows);rows.append(sum((F(1,p*k) for k in P),F()))
   for k in range(lo,hi+1):
    if k in P:site[p*k]=j
    else:zero.add(p*k)
  elif emptyrows:
   D=lcm(*range(lo,hi+1));v=[0]
   for k in range(lo,hi+1):v += [x+D//k for x in v]
   if all(x%p for x in v[1:]):zero.update(p*k for k in range(lo,hi+1))
 for d in range(a,b+1):
  if d not in zero and d not in site:site[d]=len(rows);rows.append(F(1,d))
 if endpoints:zero|={a-1,b+1}
 clauses=[]
 for d in range(a-(1 if endpoints else 0),b+(1 if endpoints else 0)):
  C={site[x] for x in (d,d+1) if x in site}
  if not C:return None
  clauses.append(tuple(sorted(C)))
 D=lcm(*(r.denominator for r in rows))
 W=[int(D*r) for r in rows]
 mods=[]
 for p in primerange(2,100):
  q=p
  while D%q==0 and q<=32768:q*=p
  if q>p:mods.append(q//p)
 return W,D,clauses,mods

def propagate(data,modonly=False):
 if data is None:return 'gap',0,0
 W,T,clauses,mods=data;dom=[3]*len(W);steps=0;forces=0
 # 1 = zero only; 2 = one only; 3 = both.
 def force(i,val):
  nonlocal forces
  new=dom[i]&val
  if new!=dom[i]:forces+=1;dom[i]=new;return True
  return False
 while True:
  old=forces;steps+=1
  if not modonly:
   for C in clauses:
    if any(dom[i]==2 for i in C):continue
    avail=[i for i in C if dom[i]&2]
    if not avail:return 'gap',steps,forces
    if len(avail)==1:force(avail[0],2)
  rem=T-sum(w for w,d in zip(W,dom) if d==2)
  for q in mods:
   mask=(1<<q)-1
   ids=[i for i,(w,d) in enumerate(zip(W,dom)) if d==3 and w%q]
   weights=[W[i]%q for i in ids]
   def grow(x,s):return (x|((x<<s)|(x>>(q-s))))&mask
   def rot(x,s):return ((x<<s)|(x>>(q-s)))&mask
   pre=[1]
   for s in weights:pre.append(grow(pre[-1],s))
   if not pre[-1]>>(rem%q)&1:return f'mod{q}',steps,forces
   # suffix tracks negative sums. Intersect forward reachable
   # with target shifted negative suffix to test each Boolean value.
   suf=1
   for k in reversed(range(len(ids))):
    s=weights[k]
    target=rot(suf,rem%q)
    off=bool(pre[k]&target)
    on=bool(pre[k]&rot(target,(-s)%q))
    if not off and not on:return f'mod{q}',steps,forces
    force(ids[k],(1 if off else 0)|(2 if on else 0))
    suf=grow(suf,(-s)%q)
   rem=T-sum(w for w,d in zip(W,dom) if d==2)
  if forces==old:return 'pass',steps,forces

if __name__=='__main__':
 lo,hi,step=map(int,sys.argv[1:]);stats=Counter();best=(0,None)
 for a in range(lo,hi,step):
  for b in range(round(2.1*a),round(3.2*a),max(1,a//15)):
   # Relax known empty rows and endpoints to compare incremental logic.
   data=build(a,b,True,False,False)
   r=propagate(data)
   stats['intervals']+=1;stats[r[0]]+=1
   if r[0]!='pass':
    baseline=propagate(data,True)
    if baseline[0]=='pass':
     stats['new_vs_modonly']+=1
     old=propagate(build(a,b,False,False,False))
     if old[0]=='pass':
      stats['new_vs_unpacked']+=1
      print('HIT',a,b,r,old,flush=True)
   else:
    if r[2]>best[0]:best=(r[2],(a,b,r))
  print(a,stats,best,flush=True)
 print('FINAL',stats,best)

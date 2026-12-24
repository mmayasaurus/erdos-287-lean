"""Find equal unit-mass binary groups whose count is restricted by
the common denominator of the other sites/packets. No gap requirement."""
from PacketConflictExperiment import patterns
from sympy import primerange
from math import lcm,isqrt,gcd
from fractions import Fraction as F
from collections import defaultdict,Counter
stats=Counter();best=[]
for a in range(1000,15001,137):
 b=3*a;groups=defaultdict(list);zero=set();used=set();other=[]
 for p in primerange(isqrt(b)+1,b+1):
  lo=(a+p-1)//p;hi=b//p
  if lo>hi:continue
  P=patterns(p,lo,hi)
  if P is None:continue
  r=sum((F(1,p*j) for j in P),F())
  if r.numerator==1:groups[r.denominator].append(p)
  else:other.append(r.denominator)
  used.update(p*j for j in range(lo,hi+1))
 D=lcm(*(other+[d for d in range(a,b+1) if d not in used]))
 ds=list(groups)
 # denominator of complement includes all other packet groups
 prefix=[D]
 for d in ds:prefix.append(lcm(prefix[-1],d))
 suffix=[1]*(len(ds)+1)
 for i in reversed(range(len(ds))):suffix[i]=lcm(ds[i],suffix[i+1])
 for i,d in enumerate(ds):
  n=len(groups[d])
  if n<2:continue
  stats['duplicate_groups']+=1; stats['free_multiple']+=any(x not in used for x in range(((a+d-1)//d)*d,b+1,d)); stats['below_a']+=d<a
  B=lcm(prefix[i],suffix[i+1]);g=d//gcd(d,B)
  if g>1:
   stats['nontrivial']+=1
   if g>n:stats['all_off']+=1
   best.append((a,b,d,n,g,groups[d]))
print(stats);print(best[:20])

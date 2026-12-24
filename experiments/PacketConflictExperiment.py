from sympy import primerange
from math import lcm,isqrt
from fractions import Fraction as F
from collections import defaultdict
from functools import lru_cache
import sys
@lru_cache(maxsize=100000)
def patterns(p,a,b):
 if b-a>=17:return None
 D=lcm(*range(a,b+1));s=[0]
 for j in range(a,b+1):
  w=D//j;s += [x+w for x in s]
 z=[m for m,x in enumerate(s) if x%p==0]
 if len(z)!=2:return None
 return [a+i for i in range(b-a+1) if z[1]>>i&1]
def probe(a,b):
 rows={};zero=set();packet={}
 for p in primerange(isqrt(b)+1,b+1):
  lo=(a+p-1)//p;hi=b//p
  if lo>hi:continue
  P=patterns(p,lo,hi)
  if P is None:continue
  rows[p]=P
  for j in range(lo,hi+1):
   d=p*j
   if j in P:packet[d]=p
   else:zero.add(d)
 # forced adjacency of the absent sites; if neither site free we can force packet.
 if any(d+1 in zero for d in zero):return 'adjacent'
 forced=set()
 for d in zero:
  for x in [d-1,d+1]:
   if x in packet:forced.add(packet[x])
 # all chosen nonzero packets must sum <=1; can also force middle via endpoints 
 mass=sum((sum((F(1,p*j) for j in rows[p]),F()) for p in forced),F())
 return ('forced',len(rows),len(forced),float(mass))
if __name__=='__main__':
 n=0;adj=0;best=(0,None)
 for a in range(1000,10001,137):
  b=round(3*a);r=probe(a,b);n+=1
  if r=='adjacent':adj+=1
  elif r[-1]>best[0]:best=(r[-1],(a,b,r))
 print('tests',n,'adjacent',adj,'max forced mass',best)

from fractions import Fraction as F
from collections import Counter
# The mass lower bound grows linearly in relative width. Compare
# to exact alternating harmonic mass for short repair intervals.
def bounds(a,b):
 lo0=F(0);lo1=None;hi0=F(0);hi1=None
 for d in range(a,b+1):
  ls=[x for x in (lo0,lo1) if x is not None]
  hs=[x for x in (hi0,hi1) if x is not None]
  lo0,lo1=min(ls)+F(1,d),lo0
  hi0,hi1=max(hs)+F(1,d),hi0
 return min(x for x in (lo0,lo1) if x is not None),max(x for x in (hi0,hi1) if x is not None)
for a,b in [(1000,1010),(1000,1050),(1000,1100),(1000,1200),(5000,5050),(5000,5250),(5000,5500)]:
 lo,hi=bounds(a,b)
 print(a,b,'minimum',float(lo),'maximum',float(hi),'pair floor',float(F((b-a+1)//2,b)))

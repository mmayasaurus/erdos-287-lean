"""After exact packet activation, compute gap-only minimum and
maximum harmonic mass with mandatory sites, using exact rational DP."""
from PacketConflictExperiment import patterns
from fractions import Fraction as F
from sympy import primerange
from math import isqrt
a,b=196,587
S=set();Z={269,538,331,353,512}
for p in [59,67,71,73,83]:
 lo=(a+p-1)//p;hi=b//p;P=patterns(p,lo,hi)
 S|={p*j for j in P};Z|={p*j for j in range(lo,hi+1) if j not in P}
def bounds(forced,omitted):
 inc=(F(0),F(0));exc=None
 for d in range(a,b+1):
  avail=[r for r in [inc,exc] if r is not None]
  ni=(min(x[0] for x in avail)+F(1,d),max(x[1] for x in avail)+F(1,d)) if avail and d not in omitted else None
  ne=inc if d not in forced else None
  inc,exc=ni,ne
 avail=[r for r in [inc,exc] if r is not None]
 return min(x[0] for x in avail),max(x[1] for x in avail)
for forced in [set(),S]:
 l,h=bounds(forced,Z)
 print(len(forced),float(l),float(h),'contains 1',l<=1<=h)

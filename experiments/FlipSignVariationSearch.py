"""Exact small sign-variation audit for the shared count/moment/mass fibers."""
from fractions import Fraction as F
from itertools import combinations
from collections import defaultdict
groups=defaultdict(list)
for k in range(1,7):
 for a in combinations(range(1,19),k):
  key=(k,sum(a),sum(x*x for x in a))
  groups[key].append(a)
pairs=0; low=0; collisions=0; minchanges=100
for L in groups.values():
 if len(L)<2:continue
 masses={a:sum((F(1,x*(x+1)) for x in a),F(0)) for a in L}
 for a,b in combinations(L,2):
  sa,sb=set(a),set(b); signs=[int(x in sa) for x in sorted(sa^sb)]
  changes=sum(i!=j for i,j in zip(signs,signs[1:]))
  pairs+=1
  if changes<=3:
   low+=1
   assert masses[a]!=masses[b]
  if masses[a]==masses[b]:
   collisions+=1;minchanges=min(minchanges,changes)
print('same-moment comparisons',pairs,'at most three sign changes',low,'exact mass collisions',collisions,'min changes',None if not collisions else minchanges)

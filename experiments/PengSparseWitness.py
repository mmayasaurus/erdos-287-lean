"""Find repeated dyadic levels within independent groups, all cross
edges satisfying difference divisibility. Tiny counterexample to
requiring every pair to have distinct values."""
from itertools import combinations
for a,b,c,d in combinations(range(1,101),4):
 if (a&-a)!=(b&-b):continue
 if all(x%(y-x)==0 for x in (a,b) for y in (c,d)):
  print(a,b,c,d);break

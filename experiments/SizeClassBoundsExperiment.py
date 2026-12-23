# Use exact size-class lift to bound maximum cardinality on each
# prime row; compare with independent unrestricted gap constraints.
from sympy import primerange
from collections import Counter
from itertools import combinations
def exact_sizes(p,cs,allow={},required=()):
 K=len(cs);q=K+1
 # direct size DP (fast independent model)
 A=[[1]+[0]*(p-1)]+[[0]*p for _ in cs]
 for i,j in enumerate(cs):
  w=pow(j,-1,p)
  for k in range(i+1,0,-1):
   if j in required:
    A[k]=[A[k-1][(r-w)%p] for r in range(p)]
   else:A[k]=[x+A[k-1][(r-w)%p] for r,x in enumerate(A[k])]
  if j in required:A[0]=[0]*p
 return [k for k in range(q) if A[k][0]]
st=Counter()
for p in primerange(17,1000):
 for k in range(2,min(p,31)):
  cs=list(range(1,k+1));sz=exact_sizes(p,cs)
  st['rows']+=1
  if max(sz)<k:st['nontrivial_max']+=1
  if len(sz)<max(sz)+1:st['internal_size_holes']+=1
  if max(sz)*2<k:st['below_half']+=1
  if max(sz)==0:st['empty_only']+=1
print(dict(st))

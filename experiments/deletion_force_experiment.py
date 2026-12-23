# Search exact deletion-child short sums satisfying new mirror/dyadic criteria.
from sympy import primerange
from itertools import combinations
from collections import Counter
results=Counter();examples={}
def counts(p,ws):
 a=[0]*p;a[0]=1
 for w in ws:a=[a[i]+a[(i-w)%p] for i in range(p)]
 return a
for p in primerange(43,600):
 for K in range(6,min(25,p)):
  J=list(range(1,K+1));w={c:pow(c,-1,p) for c in J}
  for a,b in combinations(J,2):
   F=[c for c in J if c not in (a,b)]
   t=(-w[a]-w[b])%p;V=sum(w[c] for c in F)%p
   # mirror equality V-t=t+h
   h=(V-2*t)%p
   for j in F:
    if w[j]!=h:continue
    rest=[c for c in F if c!=j];wanted=(t+h)%p
    for k in (1,2,3):
     wit=next((T for T in combinations(rest,k) if sum(w[z] for z in T)%p==wanted),None)
     if wit is not None:
      actual=counts(p,[w[x] for x in F])[t]
      assert actual>0
      results[k]+=1;examples.setdefault(k,(p,K,a,b,j,t,wit,actual))
      break
print(dict(results));print(examples)

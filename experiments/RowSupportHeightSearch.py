"""Exact experiment: measure the lower support bound of positive modular rows."""
from itertools import combinations
from math import lcm
from sympy import primerange
# Prime 137 is the numerator of H_5. Inspect all small cofactor menus.
out=[]
for k in range(2,13):
    A=lcm(*range(1,k+1))
    sums={}
    for t in range(1,k+1):
        for cs in combinations(range(1,k+1),t):
            n=sum(A//c for c in cs)
            sums[n]=min(sums.get(n,k+1),t)
    for p in primerange(k+1,max(sums)+1):
        feasible=[t for n,t in sums.items() if n%p==0]
        if not feasible: continue
        lower=next(t for t in range(1,k+1) if p<=t*k**(t-1))
        true=min(feasible)
        if lower>=3: out.append((k,p,lower,true))
print('nonempty rows with lower bound at least 3:',len(out))
print('137 fixture:',[x for x in out if x[:2]==(5,137)])
print('sharp examples:',[x for x in out if x[2]==x[3]][:20])

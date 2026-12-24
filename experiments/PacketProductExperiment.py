"""Exact short-prime-row pattern diagnostics. Products upper bound
gap choices if no forced conflict; no asymptotic or frontier claim."""
import math
from functools import lru_cache
from collections import Counter
def primes(n):
    b=bytearray(b'\1')*(n+1)
    b[:2]=b'\0\0'
    for p in range(2,math.isqrt(n)+1):
        if b[p]:b[p*p:n+1:p]=b'\0'*((n-p*p)//p+1)
    return [p for p in range(2,n+1) if b[p]]
@lru_cache(None)
def sums(lo,hi):
    L=math.lcm(*range(lo,hi+1))
    t=[0]
    for k in range(lo,hi+1):
        t += [x+L//k for x in t]
    return L,t
@lru_cache(None)
def loggap(k):
    a,b=1,2
    for _ in range(k):a,b=b,a+b
    # a=Fib(k+2)
    return math.log2(a)
for M in (1000,10000,100000,1000000):
    lo=M//3
    rows=[]; absent=set(); covered=set()
    for p in primes(M):
        if p<=math.isqrt(M):continue
        a,b=(lo+p-1)//p,M//p
        if not 1<=b-a+1<=12:continue
        L,t=sums(a,b)
        assert L%p!=0
        pat=[i for i,x in enumerate(t) if x%p==0]
        poss=0
        for i in pat:poss|=i
        P={k*p for k in range(a,b+1)}
        assert not covered&P
        covered|=P
        absent|={k*p for k in range(a,b+1) if not poss>>(k-a)&1}
        rows.append((p,a,b,pat))
    req={k+d for k in absent for d in (-1,1) if lo<=k+d<=M}
    conflict=absent&req
    survivors=Counter()
    for p,a,b,pat in rows:
        forced=sum(1<<(k-a) for k in range(a,b+1) if k*p in req)
        n=sum((i&forced)==forced for i in pat)
        survivors[n]+=1
    # relaxed bound before forcing neighboring sites; row sets disjoint.
    free=sorted(set(range(lo,M+1))-covered)
    runs=[]
    if free:
        last=free[0]; k=1
        for x in free[1:]:
            if x==last+1:k+=1
            else:runs.append(k);k=1
            last=x
        runs.append(k)
    logupper=sum(loggap(k) for k in runs)+sum(math.log2(len(pat)) for p,a,b,pat in rows)
    print(M,'rows',len(rows),'covered',len(covered),'forced omissions',len(absent),'forced conflicts',len(conflict),
          'rows after neighbors',dict(sorted(survivors.items())),
          'log2 unrestricted gap',round(loggap(M-lo+1),3),'log2 relaxed product',round(logupper,3),flush=True)

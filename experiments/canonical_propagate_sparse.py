"""Boolean necessary conditions under maximal omissions.
Use exact prime-row exclusions, and optional canonical trade clauses.
Only unit propagation, intentionally not full SAT search.
"""
from math import lcm,isqrt
from functools import lru_cache
from sympy import primerange
from collections import defaultdict,deque
@lru_cache(None)
def impossible(p,K):
    if K>=p or K>2 or p<7:return set()
    D=lcm(*range(1,K+1));vals=[0]
    for j in range(1,K+1):vals+=[v+D//j for v in vals]
    seen=0
    for m,v in enumerate(vals):
        if v%p==0:seen|=m
    return {j for j in range(1,K+1) if not seen>>(j-1)&1}
def splits(n,M):
    # near-balanced split d divides n², d<n
    for d in range((n*n+M-n-2)//(M-n-1),n):
        if n*n%d==0:
            b=n+d;c=n+n*n//d
            if c<M and c-b>=2:yield b,c
def run(a,M,trade):
    # literals positive means omitted; negative retained.
    clauses=[(-n,-(n+1)) for n in range(a,M)]
    for p in primerange(2,M+1):
        Q=int(p)
        while p*Q<=M:Q*=p
        for j in impossible(int(p),M//Q):
            if p>M//2 and a<=j*Q<=M:clauses.append((j*Q,))
    clauses.extend([(-a,),(-M,)])
    if trade:
        for n in range(a+1,M//2+1):
            for b,c in splits(n,M):
                B={b-1,b,b+1,c-1,c,c+1}-{n,a,M}
                clauses.append((-n,*sorted(B)))
    active=[set(c) for c in clauses]
    where=defaultdict(list)
    for i,C in enumerate(active):
        for x in C:where[x].append(i)
    q=deque(next(iter(C)) for C in active if len(C)==1)
    val=set()
    while q:
        x=q.popleft()
        if x in val:continue
        if -x in val:return True,len(val),len(clauses)
        val.add(x)
        for i in where[x]:active[i].clear()
        for i in where[-x]:
            C=active[i]
            if -x not in C:continue
            C.remove(-x)
            if not C:return True,len(val),len(clauses)
            if len(C)==1:q.append(next(iter(C)))
    return False,len(val),len(clauses)
n=0;new=0;extra=0
for M in range(10,2001):
    a=(38*M+99)//100
    h,b,c=run(a,M,False)
    if h:continue
    n+=1
    h2,b2,c2=run(a,M,True)
    if h2:new+=1
    elif b2>b:extra+=1
print('surviving baseline',n,'new contradictions',new,'extra propagation only',extra)

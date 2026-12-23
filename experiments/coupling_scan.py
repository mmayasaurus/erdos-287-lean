from math import lcm
from sympy import primerange
from functools import lru_cache
@lru_cache(None)
def patterns(p,K):
    if K>=p or K>17:return None
    D=lcm(*range(1,K+1))
    sums=[0]
    for j in range(1,K+1):sums += [v+D//j for v in sums]
    masks=[i for i,s in enumerate(sums) if s%p==0]
    ever=0
    for m in masks:ever|=m
    return ever,masks
def rows(M):
    for p in primerange(2,M+1):
        Q=int(p)
        while Q*p<=M:Q*=p
        K=M//Q
        pat=patterns(int(p),K)
        if pat:yield Q,K,*pat
def scan(M):
    rs=list(rows(M));omit=set()
    for Q,K,ever,masks in rs:
        omit.update(j*Q for j in range(1,K+1) if not ever&(1<<(j-1)))
    lo=(38*M+99)//100
    # Find subintervals without any adjacent omissions; inspect actual
    # retained upper endpoint and at least two forced nonadjacent sites.
    for r in range(lo,M):
        if r in omit and r+1 in omit:return None
    for Q,K,ever,masks in rs:
        need=0
        for j in range(1,K+1):
            d=j*Q
            if d>lo+1 and d<=M and (d-1 in omit or d==M or (d<M-1 and d+1 in omit)):
                need|=1<<(j-1)
        if need and not any(m&need==need for m in masks):
            if need&ever==need and need.bit_count()>=2:return Q,K,need,lo
    return None
cnt=0
for M in range(8,3000):
    a=scan(M)
    if a:print(M,a);cnt+=1
print('strict witnesses',cnt)

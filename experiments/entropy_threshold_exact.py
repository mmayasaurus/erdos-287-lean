"""Exact integer count bound for distinct reciprocal subset sums.
No primality assumptions beyond the sieve of Eratosthenes; no floating point
in the bound. This computation is not itself a Lean verification.
"""
from math import isqrt, lcm, prod
from bisect import bisect_right
from functools import lru_cache
N=100000
s=bytearray(b'\1')*(N+1);s[:2]=b'\0\0'
for p in range(2,isqrt(N)+1):
    if s[p]: s[p*p::p]=b'\0'*((N-p*p)//p+1)
P=[p for p in range(N+1) if s[p]]
@lru_cache(None)
def smooth_lcm(K,y):
    D=1
    for p in P[:bisect_right(P,y)]:
        v=p
        while v*p<=K:v*=p
        D*=v
    return D
@lru_cache(None)
def F(K):
    if K<=1: return 2**K
    if K<=15:
        D=lcm(*range(1,K+1)); b=1
        for j in range(1,K+1): b|=b<<(D//j)
        return b.bit_count()
    ans=2**K
    # y >= floor(sqrt K) ensures no denominator <=K has two prime factors >y.
    # only integers used, heuristic choice of cuts based on bit length.
    for y in {max(isqrt(K),K*a//((K.bit_length())*4),1) for a in (0,1,2,4,8,16,32)}:
        if y>=K:continue
        rows=1; rawcount=0
        for k in range(1,K//(y+1)+1):
            cnt=bisect_right(P,K//k)-bisect_right(P,max(y,K//(k+1)))
            if cnt:
                rows*=F(k)**cnt
                rawcount+=cnt*k
        D=smooth_lcm(K,y)
        # H_K <= 1 + ceil(log_2 K) by grouping powers of 2.
        a=min(D*(1+(K-1).bit_length())+1,2**(K-rawcount))*rows
        ans=min(ans,a)
    return ans
if __name__=='__main__':
    M=105922*2**10835//100000
    K=26000
    T=(M+K-1)//K
    D=smooth_lcm(K,K)
    bound=D*(1+(K-1).bit_length())
    r=1
    while T**r<=bound:r+=1
    B=F(K)*(r-1)
    print('K',K,'M bit length',M.bit_length(),'T bit length',T.bit_length(),'r',r,
          'sum count bound bits',F(K).bit_length(),'exception count bound bits',B.bit_length(),
          'site bound bits',(K*B).bit_length())
    print('Exact comparison K*B < M^(.9):', (K*B)**10 < M**9)
    print('Cofactor size vs old 1.562 log M: approximately',K/(M.bit_length()*0.69314718056*1.562))

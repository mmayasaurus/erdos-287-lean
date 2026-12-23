"""Numerical exploration of an upper bound, not a Lean certificate.
Partition n by prime p>y>=sqrt(K), then use smooth LCM or raw subset count.
Recursion uses smaller bounds for every large-prime cofactor row.
"""
from math import log, log2, isqrt, ceil, lcm
from bisect import bisect_right
from functools import lru_cache
from itertools import accumulate
from math import log1p
N=100000
s=bytearray(b'\1')*(N+1); s[:2]=b'\0\0'
for p in range(2,isqrt(N)+1):
    if s[p]: s[p*p::p]=b'\0'*((N-p*p)//p+1)
P=[p for p in range(N+1) if s[p]]
L=list(accumulate((log(p) for p in P), initial=0.0))
log2v=log(2)
@lru_cache(None)
def f(K):
    if K<=1:return K*log2v
    if K<=15:
        D=lcm(*range(1,K+1)); b=1
        for j in range(1,K+1): b|=b<<(D//j)
        return log(b.bit_count())
    a=K*log2v
    # optimize y among strategic multiples of sqrt(K) and K/log K
    for y in {max(isqrt(K), int(K/log(K)*m),1) for m in (0,.125,.25,.5,1,2,4)}:
        if y>=K: continue
        pos=bisect_right(P,y)
        # all p>y occur in separate rows, since p>sqrt(K)
        extra=0.; rawcount=0
        for k in range(1,K//(y+1)+1):
            cnt=bisect_right(P,K//k)-bisect_right(P,max(y,K//(k+1)))
            extra+=cnt*f(k)
            rawcount+=cnt*k
        # smooth LCM and harmonic range; all prime powers p^e<=K
        d=L[pos]
        for p in P[:bisect_right(P,isqrt(K))]:
            if p>y: break
            v=p*p
            while v<=K: d+=log(p);v*=p
        bound=min(d+log(2+log(K)),(K-rawcount)*log2v)+extra
        a=min(a,bound)
    return a
if __name__=='__main__':
    for Mlog in (100,1000,3261*log(10),10000*log(10)):
        lo=1;hi=min(N,ceil(Mlog*20))
        while lo<hi:
            mid=(lo+hi+1)//2
            if f(mid)<Mlog*.9:lo=mid
            else:hi=mid-1
        print('logM',Mlog,'K',lo,'ratio',lo/Mlog,'logCount',f(lo),'naive K',.9*Mlog/log2v,flush=True)

"""Exhaustive exact bitset comparison, potentially slow in Python.
For each prime 101..499, contiguous cofactor row length 6..40, and
one required site, compare exact feasibility with signed interval
certificates. Search only anchors rejected by the exact DP to count
recovery; interval soundness follows from scaled_signed_interval_excludes.
"""
from collections import Counter
from math import isqrt
stats=Counter()
for p in range(101,501):
    if any(p%d==0 for d in range(2,isqrt(p)+1)):continue
    inv=[0]+[pow(j,-1,p) for j in range(1,p)]
    mask=(1<<p)-1
    def extend(bits,w): return bits|(((bits<<w)|(bits>>(p-w)))&mask)
    for n in range(6,41):
        for a in range(1,p-n+1):
            W=inv[a:a+n]; forbidden=[]
            for i,w in enumerate(W):
                bits=1
                for j,v in enumerate(W):
                    if i!=j:bits=extend(bits,v)
                if not (bits>>(p-w))&1:forbidden.append(i)
            remaining=set(forbidden)
            stats[n,"rows"]+=1;stats[n,"requests"]+=n;stats[n,"exact"]+=len(forbidden)
            for t in range(1,(p+1)//2):
                if not remaining:break
                V=[(t*w+p//2)%p-p//2 for w in W]
                lo=sum(min(0,v) for v in V);hi=sum(max(0,v) for v in V)
                remaining={i for i in remaining if -(-(lo+max(0,V[i]))//p)<=(hi+min(0,V[i]))//p}
            stats[n,"interval"]+=len(forbidden)-len(remaining)
for n in range(6,41):
    print(n,*(stats[n,k] for k in ("rows","requests","exact","interval")))

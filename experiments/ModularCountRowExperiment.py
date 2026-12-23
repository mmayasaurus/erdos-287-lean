from sympy import primerange
from collections import Counter
def packed(p,ws,b=None):
    bits=len(ws)+1 if b is None else b+1; mask=(1<<(bits*p))-1; a=1
    low=None if b is None else sum(((1<<b)-1)<<(bits*i) for i in range(p))
    for v in ws:
        shift=bits*v;a+=((a<<shift)&mask)|(a>>(p*bits-shift))
        if low is not None:a &= low
    return a,bits
# True modular count for pinned cofactor on a reciprocal row.
# Compare low-bit tests to exact positive counts, count false zeros.
for lo,hi,k in [(100,500,15),(500,1500,22),(1500,3000,28),(3000,5000,35)]:
    stats=Counter()
    for p in primerange(lo,hi):
        cs=list(range(1,k+1));inv={j:pow(j,-1,p) for j in cs}
        for j in (2,3,k//2,k):
            t=(-inv[j])%p
            ws=[inv[i] for i in cs if i!=j]
            a,bits=packed(p,ws)
            exact=(a>>(bits*t))&((1<<bits)-1)
            stats['tests']+=1
            if exact:stats['positive']+=1
            for b in range(1,5):
                a,bits=packed(p,ws,b)
                val=(a>>(bits*t))&((1<<bits)-1)
                assert val==exact%(1<<b)
                if val:stats['positive_mod'+str(1<<b)]+=1
    print(lo,hi,k,dict(stats),flush=True)

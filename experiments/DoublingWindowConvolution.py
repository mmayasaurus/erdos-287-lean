from random import Random
from time import perf_counter
def apply_chain(p, f, a, h, mod):
    q,r=divmod(1<<h,p)
    uniform=q*sum(f)%mod
    c=[0]*p
    c[0]=(uniform+sum(f[(-j*a)%p] for j in range(r)))%mod
    t=0
    for i in range(1,p):
        u=(t+a)%p
        c[u]=(c[t]+f[u]-f[(t-(r-1)*a)%p])%mod
        t=u
    return c
def ordinary_chain(p, f, a, h, mod):
    for j in range(h):
        w=(a<<j)%p
        f=[(x+f[(i-w)%p])%mod for i,x in enumerate(f)]
    return f
rng=Random(287)
for p in (31,127,1409,65537):
    for h in (1,4,8,16,32):
        a=rng.randrange(1,p);f=[rng.randrange(8) for _ in range(p)]
        t=perf_counter();x=ordinary_chain(p,f,a,h,8);dt=perf_counter()-t
        t=perf_counter();y=apply_chain(p,f,a,h,8);ds=perf_counter()-t
        assert x==y,(p,a,h)
        if p==65537 and h in (8,16,32):print(p,h,round(dt/ds,2),'equal')
print('20 test configurations all equal, including wraparound')

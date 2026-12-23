"""Independent search for adjacent Proth-prime multiples beyond W108.
For consecutive cofactors c,c+1:
 n=c((c+1)*t*2^m+1), n+1=(c+1)(c*t*2^m+1).
Sieve t by both linear forms before expensive probable prime tests.
Actual proof requires Proth witnesses and Lean.
"""
import gmpy2 as g, random, math, json, time, itertools, multiprocessing as mp, sys
from sympy import primerange
M=105922*2**10835//100000
PR=list(primerange(3,4000))
# U~ e*n, each cofactor max (U/p) ~ e*c, so c <= 2700 for simple LCM budget.
# choose n in [0.75M, M], c in [1300,2600] or broader.
def task(args):
    c,seed,m,span=args
    rng=random.Random(seed)
    # ensure t has ~650 bits, draw contiguous blocks near desired n
    L=3*M//4; R=M-1
    s=1<<m; coef=c*(c+1)*s
    lo=(L-c+coef-1)//coef;hi=(R-c)//coef
    if hi-lo<span:return None
    t0=rng.randrange(lo,hi-span)
    B=bytearray(b'\1')*span
    for r in PR:
        for a in (c,c+1):
            z=a*pow(2,m,r)%r
            if z:
                i=(-pow(z,-1,r)-t0)%r
                B[i::r]=b'\0'*((span-1-i)//r+1) if i<span else b''
    s1=s*c;s2=s*(c+1); count=0;first=0
    for i,b in enumerate(B):
        if not b:continue
        t=t0+i; p=g.mpz(s2*t+1);q=g.mpz(s1*t+1)
        count+=1
        if not g.is_prime(p,10):continue
        first+=1
        if not g.is_prime(q,15):continue
        wp=wq=None
        for a in range(2,10000):
            if wp is None and g.powmod(a,(p-1)//2,p)==p-1:wp=a
            if wq is None and g.powmod(a,(q-1)//2,q)==q-1:wq=a
            if wp and wq:
                n=c*int(p);U=13590*(n//5000)
                # exact cofactor budget
                k=U//int(p);l=U//int(q);D=math.lcm(*range(1,max(k,l)+1))
                if D*sum(1 for _ in range(max(k,l)))>=min(p,q):
                    return ('budget too large',c,t,m,wp,wq,k,l)
                return ('HIT',c,t,m,wp,wq,k,l,str(n),str(U))
    return ('done',c,seed,count,first)
if __name__=='__main__':
    rng=random.Random(287109)
    skip=set(map(int,sys.argv[1].split(','))) if len(sys.argv)>1 and sys.argv[1] else set()
    all_tasks=[(rng.randrange(100,2500),i,10140,20000) for i in range(10000)]
    tasks=(t for t in all_tasks if t[1] not in skip)
    with mp.Pool(6) as pool:
        for r in pool.imap_unordered(task,tasks,chunksize=1):
            print(str(r)[:300],flush=True)
            if r and r[0]=='HIT':
                json.dump(r,open('proth_frontier_hit.json','w'));break

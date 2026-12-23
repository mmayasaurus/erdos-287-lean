"""Primorial wheel search, inspired by external OMA terminal certificate.
Choose shared t and consider consecutive cofactor indices c,c+1.
Only one probable-prime test per index; if it passes, check its neighbors.
"""
import gmpy2 as g,random,math,json,multiprocessing as mp,sys
from sympy import primerange
M=135913*((2701*(23716987556929788383385664835304724625960500578663040694984919567979085538616194016197574119392864802379679296821548190819348113588778240473021658620913375406657167748762899831006744041956193867252367360000*2**10140+1))//50000)
W=math.prod(primerange(2,410))
P=list(primerange(411,15000))
m=10140
def work(seed):
 rng=random.Random(109000+seed)
 # choose c around 2100 at n ~.75M, then permitted c range varies 1485..2500
 s=1<<m; t0=M//(2100*2101*s*W)
 t=W*rng.randrange(t0*8//10,t0*11//10)
 A=t*s
 lo=max(1,math.isqrt(2*M//5//A)-1)
 hi=min(2650,math.isqrt((M-1)//A)+1)
 keep=bytearray(b'\1')*(hi-lo+2)
 for p in P:
  a=A%p
  if not a:continue
  z=(-pow(a,-1,p)-lo)%p
  if z<len(keep):keep[z::p]=b'\0'*((len(keep)-1-z)//p+1)
 # only test c if a neighbor is also a sieve survivor
 cnt=0;first=0;memo={}
 def test(c):
  nonlocal cnt,first
  if c not in memo:
   cnt+=1
   memo[c]=bool(g.is_prime(g.mpz(A*c+1),10))
   if memo[c]:first+=1
  return memo[c]
 order=[c for c in range(lo,hi+1) if keep[c-lo] and keep[c-lo+1]]
 rng.shuffle(order)
 for c in order:
  n=c*(A*(c+1)+1)
  if not (n<=M and 13590*(n//5000)>M):continue
  if not test(c) or not test(c+1):continue
  p=g.mpz(A*(c+1)+1);q=g.mpz(A*c+1)
  wp=wq=None
  for a in range(2,10000):
   if wp is None and g.powmod(a,(p-1)//2,p)==p-1:wp=a
   if wq is None and g.powmod(a,(q-1)//2,q)==q-1:wq=a
   if wp and wq:
    U=13590*(n//5000);k=U//int(p);l=U//int(q)
    D=math.lcm(*range(1,max(k,l)+1))
    if sum(D//j for j in range(1,max(k,l)+1))<min(p,q):
     return ('HIT',c,t,m,wp,wq,k,l,str(n),str(U))
    break
 return ('done',seed,cnt,first)
if __name__=='__main__':
 skip=set(map(int,sys.argv[1].split(","))) if len(sys.argv)>1 and sys.argv[1] else set()
 with mp.Pool(3) as pool:
  for r in pool.imap_unordered(work,(s for s in range(1000) if s not in skip),chunksize=1):
   print(str(r)[:300],flush=True)
   if r[0]=='HIT':
    json.dump(r,open('proth_wheel_hit.json','w'));break

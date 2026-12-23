"""First certify a wheel prime and reuse it as a hub with many possible
adjacent-multiple cofactors. Exact prime certificates checked later in Lean."""
import gmpy2 as g,random,math,json,multiprocessing as mp,sys
from sympy import primerange
M=135913*((2701*(23716987556929788383385664835304724625960500578663040694984919567979085538616194016197574119392864802379679296821548190819348113588778240473021658620913375406657167748762899831006744041956193867252367360000*2**10140+1))//50000)
W=math.prod(primerange(2,410));P=list(primerange(411,15000));m=10140
def work(seed):
 rng=random.Random(287109000+seed);s=1<<m
 # p ~ M/2000, coefficient has 2^m and primorial. Test independent t values.
 t0=M//(2100*s*W)
 hits=[];tests=0;neighbors=0
 for _ in range(100):
  t=W*rng.randrange(t0*8//10,t0*11//10)
  p=g.mpz(t*s+1)
  if any(p%r==0 for r in P):continue
  tests+=1
  if not g.is_prime(p,10):continue
  hits.append(t)
  lo=max(1,M*5000//(13590*int(p)));hi=min(2650,(M-1)//int(p))
  cand=[]
  for a in range(lo,hi+1):
   for b in (a-1,a+1):
    if b<=0 or t*a%b:continue
    tq=t*a//b;q=g.mpz(tq*s+1)
    n=min(a*int(p),b*int(q))
    if n>M or 13590*(n//5000)<=M:continue
    if any(q%r==0 for r in P):continue
    cand.append((n,a,b,tq,q))
  # try farthest first
  cand.sort(reverse=True,key=lambda x:x[0])
  for n,a,b,tq,q in cand:
   neighbors+=1
   if not g.is_prime(q,10):continue
   wp=wq=None
   for w in range(2,10000):
    if wp is None and g.powmod(w,(p-1)//2,p)==p-1:wp=w
    if wq is None and g.powmod(w,(q-1)//2,q)==q-1:wq=w
    if wp and wq:
     U=13590*(n//5000);k=U//int(p);l=U//int(q)
     D=math.lcm(*range(1,max(k,l)+1))
     if sum(D//j for j in range(1,max(k,l)+1))<min(p,q):
      return {'status':'HIT','seed':seed,'t':t,'tq':tq,'m':m,'a':a,'b':b,'wp':wp,'wq':wq,'k':k,'l':l,'n':str(n),'U':str(U)}
     break
 return {'status':'done','seed':seed,'tests':tests,'neighbors':neighbors,'hubs':hits}
if __name__=='__main__':
 skip=set(map(int,sys.argv[1].split(','))) if len(sys.argv)>1 and sys.argv[1] else set()
 with mp.Pool(6) as pool:
  for r in pool.imap_unordered(work,(i for i in range(10000) if i not in skip),chunksize=1):
   print(json.dumps(r),flush=True)
   if r['status']=='HIT':
    json.dump(r,open('proth_hub_hit.json','w'));break

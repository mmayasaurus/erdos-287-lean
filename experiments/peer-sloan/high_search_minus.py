"""Targeted prime-power search with cheap modular screening before
base primality tests. Draw exact root intervals, filter p and q in
one loop, then probable-prime test first the small base and then q.
Every hit needs a separate Lean certificate."""
import gmpy2 as g,random,math,json,sys
from sympy import primerange
from decimal import Decimal as D
sys.set_int_max_str_digits(0)
seed=int(sys.argv[1]);out=sys.argv[2]
U=int(open(sys.argv[3]).read());L=(U//13590+1)*5000
r=random.Random(seed);sm=list(primerange(3,2000))
bud={}
for c in (2,4,6,8,10,12,14,16,18,20):
 k=13590*c//5000; A=math.lcm(*range(1,k+1));bud[c]=sum(A//j for j in range(1,k+1))
# Cache exact root intervals and allowed residue tables for first 12 primes.
rows={}
small=sm[:12]
for e in range(250,550):
 for c in bud:
  if (c in (4,16) and e%2==0) or (c==8 and e%3==0):continue
  lo=max(bud[c]+1,int(g.iroot((L-1)//c,e)[0])+1)
  hi=int(g.iroot(U//c,e)[0])
  lo |= 1
  if lo>hi:continue
  masks=[{p for p in range(1,z) if (c*pow(p,e,z)-1)%z} for z in small]
  if all(masks):rows[e,c]=(lo,hi,masks)
keys=list(rows);seen=set();cnt=tests=0
for i in range(500000):
 e,c=r.choice(keys);lo,hi,masks=rows[e,c]
 p=r.randrange(lo,hi+1,2)
 if p>hi or (p,e,c) in seen:continue
 seen.add((p,e,c))
 if any(p%z not in mask for z,mask in zip(small,masks)):continue
 if not g.is_prime(p,12):continue
 n=c*g.mpz(p)**e;q=n-1
 if not L<=n<=U:continue
 cnt+=1
 if any(q%z==0 for z in sm[12:]):continue
 tests+=1
 if g.is_prime(q,12):
  for a in range(3,100):
   if g.jacobi(a*a-4,q)==-1:
    print('HIT',p,e,c,a,'growth',D(int(13590*(n//5000)))/D(U),flush=True)
    json.dump(dict(p=p,e=e,c=c,a=a,q=str(q),n=str(n)),open(out,'w'));raise SystemExit
 if tests%100==0:print('progress',i,cnt,tests,flush=True)
print('done',cnt,tests)

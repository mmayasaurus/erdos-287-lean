"""Find prime-power windows in exact integer root intervals, with
randomized bases and e=250..600. Generate Pocklington-friendly q
and ensure the exact cofactor budget and overlap before screening.
The script accepts the previous n and a seed, and writes a hit.
Primality still requires Lean certificates."""
import gmpy2 as g,random,math,json,sys
from sympy import primerange
from decimal import Decimal as D
oldp,olde,oldc,seed=map(int,sys.argv[1:5]);out=sys.argv[5]
U=13590*((oldc*oldp**olde)//5000)
L=5000*(U//13590+1)
sm=list(primerange(3,4000));r=random.Random(seed)
cnt=tests=0
bud={}
for c in (2,4,6,8,10,12,14,16,18,20):
 k=13590*c//5000; A=math.lcm(*range(1,k+1));bud[c]=sum(A//j for j in range(1,k+1))
seen=set()
for i in range(300000):
 e=r.randrange(250,600); c=r.choice(tuple(bud))
 lo=max(bud[c]+1,int(g.iroot((L+c-1)//c,e)[0])+1)
 hi=int(g.iroot(U//c,e)[0])
 if lo>=hi:continue
 p=int(g.next_prime(r.randrange(lo,hi)))
 if p>hi or (p,e,c) in seen:continue
 seen.add((p,e,c))
 n=c*g.mpz(p)**e;q=n+1
 if not L<=n<=U:continue
 cnt+=1
 if any(q%z==0 for z in sm):continue
 tests+=1
 if g.is_prime(q,12):
  for a in range(2,100):
   if g.powmod(a,n,q)==1 and g.gcd(g.powmod(a,n//p,q)-1,q)==1:
    print('HIT',p,e,c,a,'growth',D(int(13590*(n//5000)))/D(U),flush=True)
    json.dump(dict(p=p,e=e,c=c,a=a,q=str(q),n=str(n)),open(out,'w'));raise SystemExit
 if tests%100==0:print('progress',cnt,tests,flush=True)

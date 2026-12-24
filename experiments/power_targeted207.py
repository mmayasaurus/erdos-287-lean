"""Sample bases directly in exact root intervals for target frontier.
A deterministic seed yields reproducible candidate order; no primality claim
until Pocklington witnesses are checked in Lean."""
import gmpy2 as g,random,math,json
from sympy import primerange
from decimal import Decimal as D
U=13590*((4*536803**573)//5000)
L=U*5000//13590+5000
sm=list(primerange(3,4000))
r=random.Random(287207)
cnt=tests=0
for i in range(200000):
 e=r.randrange(300,450)
 c=r.choice([2,4,6,8])
 # e odd and c=4 avoids trivial factorization for some candidates
 lo=int(g.iroot((L+c-1)//c,e)[0])+1
 hi=int(g.iroot(U//c,e)[0])
 if lo>=hi:continue
 p=int(g.next_prime(r.randrange(lo,hi)))
 if p>hi:continue
 n=c*g.mpz(p)**e; q=n+1
 if not (L<=n<=U):continue
 cnt+=1
 if any(q%z==0 for z in sm):continue
 tests+=1
 if g.is_prime(q,12):
  for a in range(2,100):
   if g.powmod(a,n,q)==1 and g.gcd(g.powmod(a,n//p,q)-1,q)==1:
    print('HIT',p,e,c,a,'growth',D(int(13590*(n//5000)))/D(U),flush=True)
    json.dump(dict(p=p,e=e,c=c,a=a,q=str(q),n=str(n)),open('power_targeted207.json','w'));raise SystemExit
 if tests%100==0:print('progress',cnt,tests,flush=True)

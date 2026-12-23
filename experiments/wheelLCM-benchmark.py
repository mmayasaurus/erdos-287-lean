"""Compare neighbor candidates surviving small-prime sieve at W125."""
import math,json,random,gmpy2 as g
from sympy import primerange
r=json.load(open('w125_hub_hit.json'));M=int(r['U']);m=r['m'];s=1<<m
W=math.prod(primerange(2,410));L=math.lcm(*range(1,410));P=list(primerange(411,15000))
for label,div in [('primorial',W),('lcm',L),('lcm+high power',L*2**15*3**6*5**3*7**2)]:
 t0=M//(2100*s*div);vals=[];rng=random.Random(5)
 for _ in range(8):
  t=div*rng.randrange(t0*8//10,t0*11//10);p=t*s+1
  lo=max(1,M*5000//(13590*p));hi=min(2650,(M-1)//p)
  count=0
  for a in range(lo,hi+1):
   for b in (a-1,a+1):
    if t*a%b==0:
     tq=t*a//b;q=g.mpz(tq*s+1)
     if all(q%z for z in P):count+=1
  vals.append(count)
 print(label,'mean',sum(vals)/len(vals),'range',min(vals),max(vals),flush=True)

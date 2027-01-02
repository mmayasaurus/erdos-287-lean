#!/usr/bin/env python3
"""Search for supporting adjacent-prime windows. Probable primes are candidates only;
all base primes, large primes and overlaps must be verified separately in Lean."""
import argparse, json, random, sys, time, math
from pathlib import Path
import gmpy2 as g
from sympy import primerange
sys.set_int_max_str_digits(0)
a=argparse.ArgumentParser();a.add_argument('p',type=int);a.add_argument('e',type=int);a.add_argument('c',type=int);a.add_argument('sign',type=int,choices=[1,-1]);a.add_argument('lane',type=int,choices=[1,-1]);a.add_argument('seed',type=int);a.add_argument('out');a.add_argument('--tries',type=int,default=500000);args=a.parse_args()
U=13590*((args.c*g.mpz(args.p)**args.e+(min(0,args.sign)))//5000)
# Candidate n=c*p^e must start inside the old coverage and yield a greater endpoint.
lo=U*5000//13590+5000; hi=U-2
rng=random.Random(args.seed); small=list(primerange(3,2000)); ranges=[]
for e in range(180,1000):
 for c in (10,12,14,16,18,20):
  l=int(g.iroot(lo//c,e)[0])+1; h=int(g.iroot(hi//c,e)[0]);
  k=13590*c//5000; z=math.lcm(*range(1,k+1)); l=max(l,1+sum(z//i for i in range(1,k+1)))
  if h>=l and h>1000:ranges.append((e,c,l,h))
# Pre-filter by congruences before creating the much larger integer.
count=0;test=0; seen=set();start=time.time()
for _ in range(args.tries):
 e,c,l,h=rng.choice(ranges);p=int(g.next_prime(rng.randint(l-1,h-1)))
 if p>h or (p,e,c) in seen:continue
 seen.add((p,e,c));count+=1
 if any((c*pow(p,e,q)+args.lane)%q==0 for q in small):continue
 n=c*g.mpz(p)**e; q=n+args.lane
 if not g.is_prime(q,15):
  test+=1
  if test%100==0:print(f'{count} candidates, {test} PRP tests, {time.time()-start:.1f}s',flush=True)
  continue
 if args.lane==1:
  # The eventual Lean proof checks this exact modular witness, not PRP status.
  for w in range(2,100):
   if g.powmod(w,n,q)==1 and g.gcd(g.powmod(w,n//p,q)-1,q)==1:break
  else:continue
 else:w=3
 z=dict(p=p,e=e,c=c,a=w,q=str(q),n=str(n));Path(args.out).write_text(json.dumps(z));print('CANDIDATE',p,e,c,w,flush=True);break

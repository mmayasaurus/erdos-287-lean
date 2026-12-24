"""One-prime search: n=c*p^k, n+1 prime, and p > LCM harmonic
numerator for all cofactors up to the new maximum. n+1 is
Pocklington-friendly because p^k divides n. Probable primes not proofs."""
import gmpy2 as g, math,re,time
from sympy import primerange
from fractions import Fraction
s=open('W203.lean').read()
U=int(re.search(r'def w203U : Nat := (\d+)',s)[1]); L=U*100000//271828
# n+1 must be odd, p odd implies c even
ps=list(primerange(150000,2000000))
small=list(primerange(3,2000))
bounds={}
for c in range(2,17,2):
 k=2719*c//1000+1; D=math.lcm(*range(1,k+1))
 bounds[c]=sum(D//j for j in range(1,k+1))
cnt=0; cheap=0; tests=0
for p in ps:
 cands=[c for c,v in bounds.items() if v<p]
 if not cands:continue
 k=int(math.log(U)/math.log(p))
 H=g.mpz(p)**k
 for e,h in [(k,H),(k-1,H//p),(k+1,H*p)]:
  for c in cands:
   n=c*h
   if not L<n<U:continue
   cnt+=1; q=n+1
   if any(q%r==0 for r in small):continue
   cheap+=1
   # p^k > sqrt(q) is automatic at these scales
   tests+=1
   if g.is_prime(q,12):
    print('PROBABLE HIT',p,e,c,'bits',q.bit_length(),flush=True)
    for a in range(2,100):
     if g.powmod(a,n,q)==1 and g.gcd(g.powmod(a,n//p,q)-1,q)==1:
      import json
      json.dump({'p':p,'e':e,'c':c,'a':a,'q':str(q),'n':str(n)},open('power_onehit.json','w'))
      print('witness',a,flush=True);raise SystemExit
   if tests%50==0:print('progress',cnt,cheap,tests,flush=True)
print('done',cnt,cheap,tests)

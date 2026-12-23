"""Exact rational Prouhet cell difference, modulus-preserving and
denominator-height check. No exact sum-one candidate."""
from fractions import Fraction
from math import prod,gcd,lcm
def val(n,p):
 if n==0:return 999
 v=0
 while n%p==0:n//=p;v+=1
 return v
def diff(n,s,r):
 return sum(((-1)**j.bit_count()*Fraction(1,n+s*j) for j in range(2**r)),Fraction())
for r in (2,3,4):
 s=2*3*5*7;Q=prod(p**r for p in (2,3,5,7))
 for N in (10000,100000,1000000):
  n=N
  while gcd(n,210)!=1:n+=1
  d=diff(n,s,r)
  assert gcd(d.denominator,Q)==1 and d.numerator%Q==0
  for p in (5,7):assert val(d.numerator,p)-val(d.denominator,p)==r*val(s,p)
  ds=[n+s*j for j in range(2**r)]
  L=lcm(*ds);cancel=L//d.denominator;span=ds[-1]-ds[0]
  assert L%d.denominator==0
  # Bound cancellation by lcm(1..span) (no huge factorial needed).
  assert lcm(*range(1,span+1))%cancel==0
  print('r',r,'anchor',n,'modulus',Q,'real delta',float(d),'reduced denom digits',len(str(d.denominator)),'cancel',cancel,flush=True)

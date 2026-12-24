from sympy import primerange
from collections import Counter
from fractions import Fraction as F
import math
# singleton primes > b/2 via sieve, and their nearby smaller
# prime multiples in p>b/3 satisfying numerator< p.
def scan(b):
 # Cover every possible min a with full sum 1: a ≤ b/e+1.
 # find one forbidden adjacent pair after conservative b*0.37.
 lo=(37*b+99)//100
 Z=set()
 for p in primerange(b//5+1,b+1):
  k=b//p
  D=math.lcm(*range(1,k+1))
  if p<=sum(D//j for j in range(1,k+1)):continue
  for d in range((lo+p-1)//p*p,b+1,p):
   if d-1 in Z or d+1 in Z:return min(d,d-1 if d-1 in Z else d+1)
   Z.add(d)
 return None
s=Counter();bad=[]
for b in range(10000,150001,719):
 r=scan(b);s['pass' if r else 'none']+=1
 if not r:bad.append(b)
print(s,bad)

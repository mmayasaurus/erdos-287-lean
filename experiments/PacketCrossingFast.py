from fractions import Fraction as F
from math import lcm,isqrt
from sympy import primerange
from collections import Counter
# Screen with just full-cofactor upper numerator cutoff,
# then attempt binary packet mass on only hard cases.
def precheck(a,b):
 # full left/right mass using scaled logarithmic-free 4-piece bounds.
 # exact safe rational sums via fixed-width integer scales (upper).
 D=10**8;H=[0]
 for d in range(a,b+1):H.append(H[-1]+(D+d-1)//d)
 Z=set()
 for p in primerange(isqrt(b)+1,b+1):
  k=b//p
  if k>15:continue
  L=lcm(*range(1,k+1))
  if sum(L//j for j in range(1,k+1))>=p:continue
  for d in range((a+p-1)//p*p,b+1,p):
   for n in [d-1,d]:
    if (n==d-1 and d-1 in Z) or (n==d and d+1 in Z):
     if H[n-a+1]<D and H[-1]-H[n-a+1]<D:return True
   Z.add(d)
 return False
s=Counter();examples=[]
for a in range(200,4001,53):
 for b in range(round(2.7*a),round(3.8*a),max(1,a//15)):
  if precheck(a,b):s['direct']+=1
  else:s['survivor']+=1;examples.append((a,b))
print(s,examples[:30])

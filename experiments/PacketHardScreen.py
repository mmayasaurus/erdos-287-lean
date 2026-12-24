from sympy import primerange
from collections import Counter
from math import isqrt
# choose intervals at scales beyond usual 1000–10k; screen only
# singleton primes & prime powers and endpoint primality.
def scan(a,b):
 Z=set()
 for p in primerange(2,b+1):
  q=p
  while q<=b:
   l=(a+q-1)//q;r=b//q
   if l==r:
    n=q*l
    if n==a or n==b:return 'endpoints'
    if n-1 in Z or n+1 in Z:return 'adjacent'
    Z.add(n)
   q*=p
 return 'survives'
if __name__=='__main__':
 s=Counter();examples=[]
 for a in range(10000,100001,1237):
  for b in [int(a*x) for x in [2.75,3.0,3.2,3.5,4.0,5.0,6.0,7.0]]:
   r=scan(a,b);s[r]+=1
   if r=='survives':examples.append((a,b))
 print(s,examples[:20])

"""Collision probability diagnostic for the fixed secant offsets.
A shared prime is relevant only when two edge equalities occur.
Compute residue multiplicities, not just root coverage."""
from sympy import primerange
from collections import Counter
import math
k=63;E=[(i,j) for i in range(k) for j in range(i+1,k)]
def crt(a,m,b,n):
 g=math.gcd(m,n);assert (b-a)%g==0
 return (a+m*((b-a)//g*pow(m//g,-1,n//g)%(n//g)))%math.lcm(m,n),math.lcm(m,n)
tags=[(p,p**(1+(k-1)//(p-1))) for p in primerange(2,k+1)]
N=math.prod(primerange(k+1,len(E)+1));L=math.prod(m for p,m in tags)*N
B=[]
for i in range(k):
 r,m=0,1
 for p,M in tags:
  u,v=divmod(i,p-1);r,m=crt(r,m,p**u*(v+1),M)
 r,m=crt(r,m,i%N,N);B.append(r+L*i)
for end in [5000,10000,20000,50000,100000]:
 n=0;mass=0;bits=0
 for p in primerange(len(E)+1,end):
  inv=[0]+[pow(L*j%p,-1,p) for j in range(1,k)]
  bs=[b%p for b in B]
  c=Counter((-(bs[j]-bs[i])*inv[j-i])%p for i,j in E)
  collisions=sum(v>=2 for v in c.values())
  if collisions:
   n+=1;mass+=collisions/p;bits+=math.log2(p)
 print(end,'collision primes',n,'expected distinct collision primes',round(mass,4),'prelock bits',round(bits),flush=True)

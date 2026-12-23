from sympy import primerange
from math import lcm
from collections import Counter
K=1000; A=1; B=[0]
for k in range(1,K+1):
 A=lcm(A,k); B.append(sum(A//c for c in range(1,k+1)))
for M in (10**3,10**4,10**5,10**6,10**7):
 primes=[int(p) for p in primerange(int(M**.5)+1,M+1) if M//int(p)<=K and B[M//int(p)]<p]
 F={}
 for p in primes:
  for n in range(p*((M*38//100+p-1)//p),M*99//100+1,p):F[n]=n//p
 pair=[(x,F[x],F[x+1]) for x in F if x+1 in F]; c=Counter(tuple(sorted([a,b])) for x,a,b in pair)
 print(M,len(pair),len(c),'top',c.most_common(5),'min max cofactor',min((max(a,b) for x,a,b in pair),default=0),'max',max((max(a,b) for x,a,b in pair),default=0),flush=True)

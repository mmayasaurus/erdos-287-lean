"""Finite weighted both-neighbor lower bound from a conflict-free subset
of simple forced large-prime omissions."""
from sympy import primerange
from math import log,lcm
from decimal import Decimal,getcontext
getcontext().prec=32
Q=10**25
for M in (10**4,10**5,10**6):
 a=int(M*.25);Y=int(.8*log(M));L=1;N=0;B=[0]
 for k in range(1,Y+1):
  H=lcm(L,k);N=N*(H//L)+H//k;L=H;B.append(N)
 F=set()
 for p in primerange(M//Y+1,M+1):
  k=M//p
  if k<=Y and p>B[k]:F.update(range((a+p-1)//p*p,M+1,p))
 G=[]
 for n in sorted(F):
  if a<n<M and (not G or n>G[-1]+1):G.append(n)
 H={i-1 for i in G}|{i+1 for i in G}
 mass=sum(Q//i for i in H)
 print(M,'omitted',len(G),'neighbors',len(H),'exact lower mass',Decimal(mass)/Q)

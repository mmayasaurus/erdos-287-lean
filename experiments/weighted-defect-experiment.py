import sympy as sp
from decimal import Decimal, getcontext
getcontext().prec=30
for M in [10000,100000,1000000,10000000]:
 a=8*M//10;b=9*M//10
 F=sorted(set(sp.primerange(a,b+1))|{2*p for p in sp.primerange((a+1)//2,b//2+1)})
 G=[]
 for j in F:
  if not G or j>G[-1]+1:G.append(j)
 z=[(x,y) for x,y in zip(G,G[1:]) if (y-x)%2]
 D=len(z);W=sum(Decimal(1)/y for _,y in z)
 print(M,D,'weighted',W,'unweighted',Decimal(D)/M,'ratio',W/(Decimal(D)/M))

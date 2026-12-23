"""Exact finite mass bounds from forced rows; compare sparse forced-omission
weight to raw harmonic range. This uses only simple numerator ceilings."""
from sympy import primerange
from math import lcm,log
from decimal import Decimal,getcontext
getcontext().prec=35
def run(M):
 a=max(2,int(M/2.718281828459045));Y=int(log(M)*.8)
 # exact smallest p threshold via numerator, not an asymptotic assumption
 D=1;S=0;B=[0]
 for k in range(1,Y+1):
  L=lcm(D,k);S=S*(L//D)+L//k;D=L;B.append(S)
 F=set()
 for p in primerange(M//Y+1,M+1):
  k=M//p
  if k>Y or p<=B[k]:continue
  for n in range((a+p-1)//p*p,M+1,p): F.add(n)
 Q=10**30;lower=sum(Q//n for n in F); upper=lower+len(F)
 print('M',M,'Y',Y,'omitted',len(F),'forced mass bounds',str(Decimal(lower)/Q),str(Decimal(upper)/Q),'normalized',float(Decimal(lower)/Q)*log(M)/log(log(M)),flush=True)
for M in (10000,100000,1000000,10000000):run(M)

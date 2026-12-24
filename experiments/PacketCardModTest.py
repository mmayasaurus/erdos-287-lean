from PacketConflictExperiment import patterns
from fractions import Fraction as F
from math import lcm
from sympy import primerange
a,b=196,587
S=set();Z={269,538,331,353,512}
for p in [59,67,71,73,83]:
 lo=(a+p-1)//p;hi=b//p;P=patterns(p,lo,hi)
 S|={p*j for j in P};Z|={p*j for j in range(lo,hi+1) if j not in P}
R=S|{d+e for d in Z for e in [-1,1] if a<=d+e<=b}|{a,b}
D=lcm(*[d for d in range(a,b+1) if d not in Z])
def feasible(q,k):
 mask=(1<<q)-1;I=[1]+[0]*k;O=[0]*(k+1)
 for d in range(a,b+1):
  x=0 if d in Z else D//d%q
  N=[0]*(k+1);M=[0]*(k+1)
  for j,(i,o) in enumerate(zip(I,O)):
   J=i|o
   if d not in Z and j<k:N[j+1]=((J<<x)|(J>>(q-x)))&mask
   if d not in R:M[j]=i
  I,O=N,M
 return bool((I[k]|O[k])>>(D%q)&1)
for p in primerange(2,60):
 q=p
 while D%(q*p)==0 and q*p<=5000:q*=p
 if D%q:continue
 print(q,feasible(q,207),feasible(q,208),flush=True)

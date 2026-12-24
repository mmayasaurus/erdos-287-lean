"""Test whether packet groups add information to the required
cardinality in a residual modular path. Use exact count sets via
a bitset indexed by (cardinal, residue). Feasibility isn't proof."""
from PacketConflictExperiment import patterns
from fractions import Fraction as F
from math import lcm
from sympy import primerange
a,b=196,587
S=set();Z={269,538,331,353,512}
for p in [59,67,71,73,83]:
 lo=(a+p-1)//p;hi=b//p;P=patterns(p,lo,hi)
 S|={p*j for j in P};Z|={p*j for j in range(lo,hi+1) if j not in P}
D=lcm(*[d for d in range(a,b+1) if d not in Z])
# Use exact count-layer reachability, independently test small moduli.
def counts(q,forced):
 mask=(1<<q)-1;I=[1];O=[0]
 for d in range(a,b+1):
  x=0 if d in Z else D//d%q
  N=[0]*(len(I)+1);M=[0]*(len(I)+1)
  for k,(i,o) in enumerate(zip(I,O)):
   J=i|o
   if d not in Z:N[k+1]=((J<<x)|(J>>(q-x)))&mask
   if d not in forced:M[k]=i
  I,O=N,M
 return {k for k,(i,o) in enumerate(zip(I,O)) if (i|o)>>(D%q)&1}
allold=set(range(b-a+2));allnew=allold.copy();n=0
for p in primerange(2,60):
 q=p
 while D%(q*p)==0 and q*p<=5000:q*=p
 if D%q:continue
 old=counts(q,set());new=counts(q,S)
 if not old:continue
 allold&=old;allnew&=new;n+=1
 print(q,len(old),len(new),len(old-new),flush=True)
print('modules',n,'old',min(allold),max(allold),len(allold),'new',min(allnew),max(allnew),len(allnew),'removed',sorted(allold-allnew))

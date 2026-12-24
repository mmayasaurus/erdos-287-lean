from PacketConflictExperiment import patterns
from fractions import Fraction as F
from math import lcm
from sympy import primerange
a,b=196,587
S=set();Z={269,538,331,353,512}
for p in [59,67,71,73,83]:
 lo=(a+p-1)//p;hi=b//p;P=patterns(p,lo,hi)
 S|={p*j for j in P};Z|={p*j for j in range(lo,hi+1) if j not in P}
R=S|{d+e for d in Z for e in [-1,1] if a<=d+e<=b}
D=lcm(*[d for d in range(a,b+1) if d not in Z])
assert not R&Z
print('after five packets and gap neighbors:',len(R),'selected',len(Z),'omitted')
print('remaining rational mass',1-sum(F(1,d) for d in R))
mods=[]
for p in primerange(2,b+1):
 q=p
 while q<=32768 and D%q==0:q*=p
 if q>p:mods.append(q//p)
def path(q,forced,omitted):
 M=(1<<q)-1;I=1;O=0
 for d in range(a,b+1):
  x=0 if d in omitted else D//d%q
  J=I|O
  I,O=(((J<<x)|(J>>(q-x)))&M if d not in omitted else 0, I if d not in forced else 0)
 return bool((I|O)>>(D%q)&1)
old=[q for q in mods if not path(q,set(),Z)]
new=[q for q in mods if not path(q,R,Z)]
print('individual prime power restrictions: old',old,'new',new)
# Pair modest moduli (CRT), maintaining path and known forced sites.
pairs=[]
for i,q in enumerate(mods):
 for r in mods[i+1:]:
  if q*r>100000:continue
  if not path(q*r,R,Z) and path(q*r,set(),Z):pairs.append((q,r))
print('incremental pair exclusions',pairs)
# Restrict to modules where baseline is feasible. Check if combined
# target alone becomes infeasible; compare both with and without packet mass.
ok=[q for q in mods if path(q,set(),Z)]
print('feasible individual modulus count',len(ok))
n=0;bad=0;added=[]
for i,q in enumerate(ok):
 for r in ok[i+1:]:
  if q*r>100000:continue
  n+=1
  if not path(q*r,R,Z):
   bad+=1
   if path(q*r,set(),Z):added.append((q,r))
print('feasible pair tests',n,'conflicts',bad,'incremental',added)

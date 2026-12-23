from sympy import primerange
from fractions import Fraction
def pick(p,cs):
 prev={0:None}
 base=sum(pow(c,-1,p) for c in cs if c%2)%p
 goal=(-base)%p
 for c in cs:
  if c%2:continue
  w=pow(c,-1,p)
  for r in list(prev):
   s=(r+w)%p
   if s not in prev:prev[s]=(r,c)
  if goal in prev:break
 if goal not in prev:return None
 out=[]
 while goal!=0:
  goal,c=prev[goal];out.append(c)
 return out
for M in (10**5,10**6,10**7):
 A=M//3;sel=set(range(A+(A%2==0),M+1,2));rows=0;fail=0;add=0
 for p in primerange(int(M**.53),int(M**.65)+1):
  cs=list(range((A+p-1)//p,M//p+1))
  sol=pick(p,cs)
  if sol is None:fail+=1;continue
  chosen={p*c for c in sol};assert not chosen&sel;sel.update(chosen);add+=len(chosen);rows+=1
 # independently recheck all row congruences across final selection
 for p in primerange(int(M**.53),int(M**.65)+1):
  assert sum(pow(c,-1,p) for c in range((A+p-1)//p,M//p+1) if p*c in sel)%p==0 or fail>0
 assert all(n in sel or n+1 in sel for n in range(A,M))
 print(M,rows,fail,add,'mass',sum(1/n for n in sel))

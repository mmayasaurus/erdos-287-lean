# Same joint-grid test but enforce each candidate middle pattern and
# recursively propagate unique-maximal-valuation omissions and adjacency.
from fractions import Fraction
from math import lcm,gcd,ceil,floor
from itertools import product
from sympy import factorint
from functools import lru_cache
def hsum(xs):return sum((Fraction(1,d) for d in xs),Fraction(0))
def has_point(lo,hi,G):return ceil(lo*G)<=floor(hi*G)
@lru_cache(None)
def keys(M):return [p**e for p,e in factorint(lcm(*range(1,M+1))).items()]
def prop(S,K,a,M):
 S=set(S);K=set(K)|{a,M}
 while True:
  D=lcm(*S) if S else 1
  bad=set()
  for p,e in factorint(D).items():
   q=p**e;row=[n for n in S if n%q==0]
   if len(row)==1:bad.add(row[0])
  if bad&K:return None
  S-=bad
  if not K<=S:return None
  for i in range(a,M):
   if i not in S and i+1 not in S:return None
   if i not in S:K.add(i+1)
   if i+1 not in S:K.add(i)
  if not bad:return sorted(S),K
def scan(a,M):
 p=prop(range(a,M+1),{a,M},a,M)
 if not p:return (0,0,0,0)
 S,K=p
 if hsum(S)<1 or hsum(K)>1:return (0,0,0,0)
 s=set(S);count=ind=joint=0
 for x in range(a+3,M-7):
  for g,h in product([1,2],repeat=2):
   B=[x,x+g,x+g+h];O=set(range(x,B[-1]+1))-set(B)
   if not set(B)<=s or O&K:continue
   z=prop(s-O,K|set(B),a,M)
   if not z:continue
   T,J=z
   if hsum(T)<1 or hsum(J)>1:continue
   L=[d for d in T if d<x];R=[d for d in T if d>B[-1]]
   GL=gcd(lcm(*L),lcm(*B,*R));GR=gcd(lcm(*L,*B),lcm(*R))
   t=hsum(B);lo=max(hsum(J&set(L)),1-t-hsum(R));hi=min(hsum(L),1-t-hsum(J&set(R)))
   count+=1
   if lo>hi or not has_point(lo,hi,GL) or not has_point(lo+t,hi+t,GR):continue
   ind+=1
   c=t*GL*GR
   if c.denominator!=1:joint+=1;continue
   gg=gcd(GL,GR);rhs=-int(c)
   if rhs%gg:joint+=1;continue
   mod=GL//gg; z0=(rhs//gg)*pow(GR//gg,-1,mod)%mod if mod>1 else 0
   shift=Fraction(z0,GL)
   if not has_point(lo-shift,hi-shift,gg):joint+=1
 return len(S),count,ind,joint
if __name__=='__main__':
 n=c=i=j=0;cases=[]
 for M in range(30,151):
  for a in range(max(2,M//8),M//2):
   r=scan(a,M)
   if r[1]:n+=1;c+=r[1];i+=r[2];j+=r[3]
   if r[3] and len(cases)<5:cases.append((a,M,r))
 print(n,c,i,j,cases)

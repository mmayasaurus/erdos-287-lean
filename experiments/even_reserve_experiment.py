from sympy import primerange
from math import gcd,log
def reach(p,cs):
 mask=(1<<p)-1; b=1
 for c in cs:
  w=pow(c,-1,p);b|=((b<<w)|(b>>(p-w)))&mask
 return b
for M in (10000,100000,1000000):
 # medium prime bands; all odd backbone and optional even multiples
 ps=list(primerange(int(M**.53),int(M**.65)+1));sat=0;partial=0;fail=0
 for p in ps:
  cs=list(range((M//3+p-1)//p,M//p+1))
  if any(c%p==0 for c in cs):continue
  even=[c for c in cs if c%2==0]
  base=sum(pow(c,-1,p) for c in cs if c%2)%p
  bits=reach(p,even)
  if bits==(1<<p)-1:sat+=1
  elif bits>>((-base)%p)&1:partial+=1
  else:fail+=1
 print(M,len(ps),sat,partial,fail)

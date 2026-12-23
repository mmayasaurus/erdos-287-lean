from math import lcm
from fractions import Fraction
for r in [2,3,4]:
 s=6;span=s*(2**r-1);B=lcm(*range(1,span+1));c=[]
 for n in range(1000,2000):
  L=lcm(*(n+s*j for j in range(2**r)))
  z=sum(((-1)**j.bit_count()*Fraction(1,n+s*j) for j in range(2**r)),Fraction())
  C=L//z.denominator
  assert B%C==0
  c.append(C)
 print(r,'anchors',len(c),'max LCM cancel',max(c),'nontrivial',sum(x>1 for x in c))

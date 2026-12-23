from fractions import Fraction
from math import lcm
from collections import Counter
c=Counter()
for a in range(1,100001):
 for g in (1,2):
  for h in (1,2):
   T=(a,a+g,a+g+h)
   R=sum(map(lambda d:Fraction(1,d),T)).denominator
   loss=lcm(*T)//R
   assert loss==(3 if g+h==3 and a%9==3 else 1),(T,loss)
   c[g,h,loss]+=1
print(c)

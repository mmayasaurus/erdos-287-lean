# An abstract example demonstrating compatibility vs intersection in a
# narrow mass interval. Search for a real concrete local pattern where
# two independent grids meet the interval but no common shifted point does.
from fractions import Fraction as F
from math import gcd,lcm,ceil,floor
for G in range(2,25):
 for H in range(2,25):
  for a in range(2,30):
   t=F(1,a)+F(1,a+1)
   if lcm(G,H)%t.denominator:continue
   for c in range(1,50):
    lo=F(c,100);hi=lo+F(1,10)
    if hi+t>1:continue
    # both independent
    if ceil(lo*G)>floor(hi*G) or ceil((lo+t)*H)>floor((hi+t)*H):continue
    good=any(((F(z,G)+t)*H).denominator==1 for z in range(ceil(lo*G),floor(hi*G)+1))
    if not good:
     print(G,H,a,t,lo,hi);quit()

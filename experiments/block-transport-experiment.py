from math import gcd,lcm,log
from fractions import Fraction
for m in (100,1000,10000,100000):
 h=min(m,2000)
 blocks=[range(i,min(i+9,m+h)) for i in range(m,m+h,9)]
 rs=[sum((Fraction(1,n) for n in b),Fraction()).denominator for b in blocks]
 demand=0;cap=0;miss=0;exactmiss=0
 for i,R in enumerate(rs):
  Others=rs[:i]+rs[i+1:]
  c=sum(log(gcd(R,b)) for b in Others)
  if c<log(R):miss+=1
  if lcm(*Others)%R:exactmiss+=1
  demand+=log(R);cap+=c
 print(m,h,len(rs), 'log demand',round(demand,2),'log cap',round(cap,2),'ratio',round(cap/demand,3),'product deficient blocks',miss,'LCM deficient blocks',exactmiss)

# Find conditional component-grid exclusions in actual partial
# Egyptian fraction instances. The total available suffix mass
# is at least the residual; each grid can separately attain a
# rational mass in the rough interval; the joint residue fails.
from fractions import Fraction as F
from math import lcm,gcd,ceil,floor
import random
r=random.Random(287)
count=0
for _ in range(50000):
 a=r.randrange(3,30); n=r.randrange(3,10)
 P=[a]
 for j in range(n):P.append(P[-1]+r.randrange(1,3))
 rem=1-sum(map(lambda d:F(1,d),P))
 if not 0<rem<1:continue
 M=P[-1]+r.randrange(5,26)
 U=list(range(P[-1]+1,M+1)); L=lcm(*U)
 if L%rem.denominator:continue
 # split selected possible suffix sites by even/odd
 X=U[::2];Y=U[1::2]
 A=lcm(*X);B=lcm(*Y)
 T=rem*A*B
 if T.denominator!=1:continue
 T=T.numerator
 m=A//gcd(A,B)
 if m<=1:continue
 # Endpoint M is mandatory; disjoint consecutive pairs inside either
 # component supply no additional constraints in this simple relaxation.
 xlo=F(1,M) if M in X else F(0)
 ylo=F(1,M) if M in Y else F(0)
 xhi=sum(F(1,d) for d in X);yhi=sum(F(1,d) for d in Y)
 lo=max(ceil(xlo*A),ceil((rem-yhi)*A),0);hi=min(floor(xhi*A),floor((rem-ylo)*A))
 if lo>hi:continue
 g=gcd(A,B)
 if T%g:continue
 res=(T//g*pow(B//g,-1,m))%m
 first=lo+(res-lo)%m
 if first>hi:
  count+=1
  if count<=5:print(P,M,'rem',rem,'A',A,'B',B,'T',T,'slice',lo,hi,'mod',m,'res',res,flush=True)
print('grid exclusions',count)

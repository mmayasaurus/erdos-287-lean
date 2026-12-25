from math import gcd,lcm
from fractions import Fraction
import itertools,random
def solve(B,menus):
 prefix=[1];suffix=[1]*(len(B)+1)
 for b in B:prefix.append(lcm(prefix[-1],b))
 for i in range(len(B)-1,-1,-1):suffix[i]=lcm(suffix[i+1],B[i])
 G=[gcd(a,b) for a,b in zip(prefix,suffix)]
 states={0};peak=1
 for i,d in enumerate(B):
  a,b=G[i:i+2]
  states={num//(a*d) for x in states for y in menus[i] if (num:=b*(d*x+a*y))%(a*d)==0}
  peak=max(peak,len(states))
 return states,peak,G
rng=random.Random(287401)
for _ in range(500):
 n=rng.randrange(1,8);B=[rng.randrange(2,18) for _ in range(n)];menus=[rng.sample(range(8),rng.randrange(1,4)) for _ in B]
 actual={sum((Fraction(x,d) for x,d in zip(v,B)),Fraction()) for v in itertools.product(*menus)}
 actual={x.numerator for x in actual if x.denominator==1}
 assert actual==solve(B,menus)[0]
print('500 exact arbitrary-grid cases matched.')
# alternating disjoint blocks of nonnested denominators
B=[6,10,15,14,21,33,55,77,143]
menus=[[0,1,2,3,4,5]]*len(B)
r,peak,G=solve(B,menus)
print('grids',B,'boundary grids',G,'peak states',peak,'global LCM',lcm(*B),'integer totals',sorted(r))

from fractions import Fraction
import random,itertools
def carry(xs,ys,b):
 return {x+y//b for x in xs for y in ys if y%b==0}
def solve(menus,radices):
 R=set(menus[-1]);maxstates=len(R)
 for v,b in zip(reversed(menus[:-1]),reversed(radices)):
  R=carry(v,R,b);maxstates=max(maxstates,len(R))
 return R,maxstates
rng=random.Random(287401)
for _ in range(500):
 h=rng.randrange(1,8);rs=[rng.randrange(2,5) for _ in range(h)]
 menus=[rng.sample(range(8),rng.randrange(1,4)) for _ in range(h+1)]
 Ds=[1]
 for b in rs:Ds.append(Ds[-1]*b)
 actual={sum((Fraction(x,B) for x,B in zip(t,Ds)),Fraction()) for t in itertools.product(*menus)}
 actual={x.numerator for x in actual if x.denominator==1}
 assert solve(menus,rs)[0]==actual
print('500 exact fixtures matched')
menus=[[0,1,2,3] for _ in range(1001)];radices=[2]*1000
r,n=solve(menus,radices);print('1001 levels, 2^1000 denominator, max reachable states',n,'result',sorted(r))

from fractions import Fraction as F
from math import lcm
from random import Random
from time import perf_counter
rng=Random(287)
# compare rational enumeration with compressed DP using only active row weights
for p,e,ds,a in [(13,1,[39,52,65],[21,23,24,25,26,28,30]),
(2,1,list(range(8,23,2)),[5,6]),(3,1,list(range(9,22,3)),[5,6])]:
 D=lcm(*ds,*a);v=0;t=D
 while t%p==0:t//=p;v+=1
 m=p**max(0,v+1-e)
 S=sum(D//d for d in a)
 R={0}
 for d in ds:R|={(x+D//d)%m for x in R}
 exact=any((F(S,D)+sum((F(1,d) for i,d in enumerate(ds) if mask>>i&1),F())).denominator%p**e for mask in range(1<<len(ds)))
 print('fixture',p,e,'modulus',m,'reachable',len(R),'DP',(-S)%m in R,'exact',exact)
 assert ((-S)%m in R)==exact
# Search prime rows with many candidate choices efficiently, for anchored unreachable targets;
# only active rows with at least one carrier, and no level exceeding greatest allowed denominator.
from sympy import factorint
found=0;large=0;checked=0
for _ in range(20000):
 M=rng.randrange(30,1200);a=rng.randrange(max(2,M//5),max(3,M//2));b=rng.randrange(a+1,M)
 A=[a]
 while A[-1]<b:A.append(min(b,A[-1]+rng.randrange(1,3)))
 S=sum((F(1,d) for d in A),F())
 if S>=1:continue
 Q=[(int(p),e) for p,e in factorint(S.denominator,limit=2000).items() if p<=M]
 if any(p**e>M or not any(d%p**e==0 for d in range(b+1,M+1)) for p,e in Q):continue
 for p,e in Q:
  q=p**e;ds=[d for d in range(b+1,M+1) if d%q==0]
  if not ds:continue
  D=lcm(S.denominator,*ds);v=0;t=D
  while t%p==0:t//=p;v+=1
  m=p**max(0,v+1-e)
  if m>20000:continue
  target=(-S.numerator*(D//S.denominator))%m
  R={0}
  for d in ds:
   R|={(x+D//d)%m for x in R}
   if len(R)==m:break
  checked+=1
  if len(ds)>=20:large+=1
  if target not in R and len(ds)>=2:
   print('unreachable',A,M,p,e,ds,'mod',m,'target',target,'reachable',len(R),flush=True)
   found+=1
   if found>=4:break
 if found>=4:break
print('checked',checked,'large',large,'found',found,'trials',_+1)

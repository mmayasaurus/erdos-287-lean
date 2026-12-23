from fractions import Fraction as Q
from math import lcm,gcd
from random import Random
rng=Random(287)
# Dense lists, arbitrary test subjects; compare raw and reduced exterior covers.
def bad(s,blocksize):
 b=[s[i:i+blocksize] for i in range(0,len(s),blocksize)]
 den=[sum((Q(1,n) for n in row),Q()).denominator for row in b]
 raw=[lcm(*row) for row in b]
 ans=[]
 for v in (raw,den):
  before=[1];after=[1]
  for r in v:before.append(lcm(before[-1],r))
  for r in v[::-1]:after.append(lcm(after[-1],r))
  ans.append(sum(lcm(before[i],after[len(v)-i-1])%r!=0 for i,r in enumerate(den)))
 return ans,len(b)
for m in (100,1000,10000):
 for k in (3,9,27):
  gains=0;counts=[0,0];blocks=0
  for t in range(25):
   s=[m]
   while s[-1]<2*m:
    s.append(s[-1]+rng.randrange(1,3))
   a,nb=bad(s,k);counts=[x+y for x,y in zip(counts,a)];gains+=a[1]>a[0];blocks+=nb
  print(m,k,'blocks',blocks,'raw rejects',counts[0],'reduced rejects',counts[1],'lists improved',gains,flush=True)

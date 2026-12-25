"""Check stripe count / sign pattern bounds in finite gap-compatible repairs."""
from itertools import product
from fractions import Fraction as F
cases=0; diffs=0; max_changes=0
for lens in [(1,2,3),(3,4,5,2),(2,2,2,2,2),(1,3,4,2,1),(4,4,4)]:
 starts=[]; offset=1
 for n in lens:
  starts.append([offset+2*i for i in range(n)])
  offset+=2*n+2
 choices=[]
 for ts in product(*(range(n+1) for n in lens)):
  bits=tuple(i>=t for t,n in zip(ts,lens) for i in range(n))
  xs=sum(starts,[])
  mass=sum((F(1,x*(x+1)) for x,b in zip(xs,bits) if b),F(0))
  mom=(sum(bits),sum(x for x,b in zip(xs,bits) if b),sum(x*x for x,b in zip(xs,bits) if b))
  choices.append((ts,bits,mass,mom))
 for i,(a,b,m1,q1) in enumerate(choices):
  for c,d,m2,q2 in choices[i+1:]:
   h=sum(u!=v for u,v in zip(a,c))
   signs=[int(u) for u,v in zip(b,d) if u!=v]
   ch=sum(x!=y for x,y in zip(signs,signs[1:]))
   assert ch<=h-1
   cases+=1
   if q1==q2 and m1==m2:
    assert h>=5
    diffs+=1
   max_changes=max(ch,max_changes)
print('stripe comparisons:',cases,'max sign changes:',max_changes,'same count/moments/mass collisions:',diffs)

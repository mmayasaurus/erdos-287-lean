"""Test the exact suffix residual discriminant, and integer moment rigidity."""
from fractions import Fraction
from math import isqrt
from itertools import product
from random import Random
R=Random(287)
# enumerate synthetic gap<=2 prefixes near a randomly chosen scale,
# only retain prefix residual >0 and matching next two-site mass range.
trials=0;close=0;square=0;matches=0
for _ in range(5000):
    a=R.randint(2,200)
    x=a
    r=Fraction(1)-Fraction(1,x)
    while r>0:
        if Fraction(1,x+2)+Fraction(1,x+4)<=r<=Fraction(1,x+1)+Fraction(1,x+2):
            close+=1
            for d in (1,2):
                u,v=r.numerator,r.denominator
                D=u*u*d*d+4*v*v
                z=isqrt(D)
                if z*z==D:
                    square+=1
                    q=Fraction(2*v-u*d+z,2*u)
                    if q.denominator==1 and x<q<=x+2:
                        matches+=1
            break
        if r<Fraction(1,x+2):break
        x+=R.randint(1,2)
        r-=Fraction(1,x)
    trials+=1
print('prefix trials',trials,'mass-compatible two-site residuals',close,'square tests passed',square,'actual suffix completions',matches)
# Show integer moment digits for a synthetic short suffix at a huge M.
M=10**30+13;D=1000
S=[i for i in range(D+1) if i%5 not in (1,3)]
s=sum((Fraction(1,M-x) for x in S),Fraction())
r=s
for j in range(4):
    scaled=r*M**(j+1)
    true=sum(x**j for x in S)
    rem=scaled-true
    width=Fraction(len(S)*D**(j+1),M-D)
    print('moment',j,'true',true,'recovered',scaled.numerator//scaled.denominator,'width',float(width), 'checked',0<=rem<=width)
    r-=Fraction(true,M**(j+1))
# Exact interval feasibility of the first moment for gap<=2 suffix,
# fixed endpoints in offsets 0,D and fixed cardinal N.
def moment_range(D,N):
    # N-1 increments 1 or 2, exactly D-(N-1) twos.
    k=D-(N-1)
    if k<0 or k>N-1:return None
    base=N*(N-1)//2
    return base+k*(k+1)//2,base+k*(2*N-k-1)//2
for D in range(2,13):
  for N in range(2,D+2):
    mr=moment_range(D,N)
    vals=set()
    for gaps in product((1,2),repeat=N-1):
      if sum(gaps)!=D:continue
      pos=0;s=0
      for g in gaps:pos+=g;s+=pos
      vals.add(s)
    assert not vals if mr is None else min(vals)==mr[0] and max(vals)==mr[1] and len(vals)==mr[1]-mr[0]+1
print('all 77 small gap/cardinality configurations agree with exact contiguous first-moment range')

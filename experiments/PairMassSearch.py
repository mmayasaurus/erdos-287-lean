"""Enumerate nontrivial medium-prime row patterns on modest intervals
then score pairwise gap-aware reciprocal maxima exactly in integers."""
from itertools import product
from math import lcm,isqrt
from sympy import primerange
from functools import lru_cache
from fractions import Fraction
@lru_cache(None)
def row(a,b,p):
 ds=tuple(range((a+p-1)//p*p,b+1,p));js=[d//p for d in ds];D=lcm(*js)
 if len(js)>14:return None
 opts=[]
 for bits in product((0,1),repeat=len(js)):
  if sum(x*(D//j) for x,j in zip(bits,js))%p==0:
   opts.append((frozenset(d for d,x in zip(ds,bits) if not x),sum((Fraction(1,d) for d,x in zip(ds,bits) if x),Fraction())))
 if len(opts)<2:return None
 return ds,opts,max(v for _,v in opts)
def ex(a,b):
 rows=[(p,r) for p in primerange(isqrt(b)+1,b+1) if (r:=row(a,b,p))]
 if not rows:return None
 mass=sum((r[2] for _,r in rows),Fraction())+sum((Fraction(1,d) for d in range(a,b+1) if all(d%p for p,_ in rows)),Fraction())
 if mass<1 or mass>Fraction(102,100):return None
 best=Fraction(0);pair=None
 for i,(p,(ds,ops,v)) in enumerate(rows):
  for q,(es,oq,w) in rows[i+1:]:
   if not any(abs(d-e)==1 for d in ds for e in es):continue
   possible=[x+y for A,x in ops for B,y in oq if not any(a-1 in B or a+1 in B for a in A)]
   if not possible:return (a,b,p,q,1,0)
   loss=v+w-max(possible)
   if loss>best:best=loss;pair=(p,q)
 if mass-best<1:return a,b,pair,float(mass),float(mass-best)
if __name__=='__main__':
 hits=[]
 for a in range(50,151):
  for b in range(round(2.7*a),round(3.2*a)):
   r=ex(a,b)
   if r:hits.append(r);print('HIT',r,flush=True)
  if a%10==0:print('progress',a,len(hits),flush=True)
 print('total',len(hits))

from math import lcm
from fractions import Fraction as Q
from sympy import primerange
def mask_counts(a,b,p,weights,forbid):
 # x/y previous selected/omitted. Bits record exact number selected.
 x=[0]*p;y=[0]*p;x[weights.get(a,0)]=2
 for d in range(a+1,b+1):
  w=weights.get(d,0)
  x,y=([((x[(r-w)%p]|y[(r-w)%p])<<1) if d not in forbid else 0 for r in range(p)], x if d!=b else [0]*p)
 return x[0]
def countband(a,b):
 out=0
 for n in range((b-a+1)//2+1,b-a+2):
  lo=sum(1/min(a+2*i,b-(n-1-i)) for i in range(n))
  hi=sum(1/max(a+i,b-2*(n-1-i)) for i in range(n))
  if lo<=1+1e-12 and hi>=1-1e-12:out|=1<<n
 return out
def scan():
 for a in range(20,130):
  for b in range(2*a, min(8*a,600)+1):
   if sum(1/d for d in range(a,b+1))<1:continue
   if sum(1/d for d in range(a,b,2))+1/b>1:continue
   band=countband(a,b)
   if not band:continue
   for p in primerange(2,min(101,b+1)):
    h=p
    while p*h<=b:h*=p
    w={d:pow(d//h,-1,p) for d in range(((a+h-1)//h)*h,b+1,h)}
    if len(w)<3 or len(w)>14 or a in w or b in w:continue
    subs=[(0,0)]
    for i,v in enumerate(w.values()):subs += [((r+v)%p,m|(1<<i)) for r,m in subs]
    z=[m for r,m in subs if r==0]
    if len(z)<2 or __import__("functools").reduce(int.__or__,z)!=((1<<len(w))-1):continue
    m=mask_counts(a,b,p,w,set())
    if m and not (m&band) and min(k for k in range(b-a+2) if band>>k&1)<=b-a-2 and max(k for k in range(b-a+2) if band>>k&1)>=(b-a+1)//2+3:
     print('HIT',a,b,p,h,'band',[k for k in range(b-a+2) if band>>k&1],'modcounts',[k for k in range(b-a+2) if m>>k&1],flush=True)
     return
  if a%10==0:print('progress',a,flush=True)
scan()

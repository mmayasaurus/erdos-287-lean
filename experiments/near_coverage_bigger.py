from math import log
from sympy import primerange
def reach(p,cs):
 mask=(1<<p)-1;b=1
 for c in cs:
  w=pow(c,-1,p);b|=((b<<w)|(b>>(p-w)))&mask
 return b
for P in (500,2000,10000,50000):
 count=0;ex=None
 for p in primerange(P,2*P):
  for H in range(max(7,int(2*log(p,2))),min(100,int(3*log(p,2))+12)):
   cs=list(range((H+1)//2,H+1)); mask=(1<<p)-1
   if reach(p,cs)!=mask:continue
   for i,a in enumerate(cs):
    for b in cs[i+1:]:
     B=reach(p,[x for x in cs if x not in (a,b)])
     if B.bit_count()!=p-1:continue
     u,v=pow(a,-1,p),pow(b,-1,p)
     if (B>>(-u%p)&1) and (B>>(-v%p)&1) and not (B>>(-(u+v)%p)&1):
      ex=(p,H,a,b,(-u-v)%p);break
    if ex:break
   if ex:break
  if ex:break
 print(P,ex,flush=True)

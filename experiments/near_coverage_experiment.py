from math import log
from sympy import primerange
# All residues of a free subset, for a fixed pair of contacts and pin set.
def reach(p,cs):
 mask=(1<<p)-1;b=1
 for c in cs:
  w=pow(c,-1,p);b|=((b<<w)|(b>>(p-w)))&mask
 return b
# Reproduce explicit narrow-hole examples with both single requests,
# while the joint request sits in a hole.
best=None;cnt=0
for p in primerange(101,1500):
 for H in range(max(5,int(log(p,2))),min(40,int(3*log(p,2))+8)):
  cs=list(range((H+1)//2,H+1))
  for a in cs:
   for b in cs:
    if a>=b:continue
    B=reach(p,[x for x in cs if x not in (a,b)])
    n=p-B.bit_count()
    if n==0:continue
    u,v=pow(a,-1,p),pow(b,-1,p)
    if (B>>(-u%p)&1) and (B>>(-v%p)&1) and not (B>>(-(u+v)%p)&1):
     cnt+=1;t=(n/p,p,H,a,b,n)
     if best is None or t<best:
      best=t;print('best',t,flush=True)
     if n==1:print('one missing target',t,'count',cnt);raise SystemExit
print('count',cnt,'best',best)

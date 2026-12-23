from collections import Counter
from math import prod
def vp(d,p):
 v=0
 while d%p==0:d//=p;v+=1
 return v
def test(a,b,primes,depth):
 es=[tuple(vp(k,p) for p in primes) for k in range(a,b+1)]
 E=[max(x[i] for x in es) for i in range(len(primes))]
 if min(E)<depth:return
 mod=prod(p**depth for p in primes);w=[]
 for k,V in zip(range(a,b+1),es):
  u=k//prod(p**v for p,v in zip(primes,V))
  w.append(prod(pow(p,e-v,mod) for p,e,v in zip(primes,E,V))*pow(u,-1,mod)%mod)
 mask=(1<<mod)-1
 def rot(x,w):return ((x<<w)|(x>>(mod-w)))&mask
 x0=0;x1=1<<w[0]
 for v in w[1:-1]:
  x0,x1=x1,rot(x0|x1,v)
 x=rot(x0|x1,w[-1])
 return ((x&1)!=0, x.bit_count(),mod)
for n in (100,1000,10000):
 for primes,depth in [((2,3,5,7),1),((2,3,5,7),2),((2,3,5),3)]:
  c=Counter()
  for b in (n,n+1,round(n*1.3),round(n*1.7)):
   for alpha in (.15,.25,.35):
    r=test(int(b*alpha),b,primes,depth)
    if r:
     c['tested']+=1;c['zero']+=r[0];c['all']+=r[1]==r[2]
  print(n,primes,depth,dict(c),flush=True)

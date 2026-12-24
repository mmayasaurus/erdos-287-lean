"""Construct Chen's equispaced-style template by incremental CRT repair.
Unlike a worst-case bound, this is an explicit one-off certificate."""
import math,random
from sympy import primerange
def crt(a,m,b,n):
 g=math.gcd(m,n)
 if (b-a)%g:raise ValueError('incompatible')
 return (a+m*((b-a)//g*pow(m//g,-1,n//g)%(n//g)))%math.lcm(m,n),math.lcm(m,n)

def construct(k):
 ps=list(primerange(2,k+1))
 tags=[(p,p**(1+(k-1)//(p-1))) for p in ps]
 L=math.prod(m for p,m in tags)
 N=math.prod(primerange(k+1,k*(k-1)//2+1))
 L*=N
 # tags ensure local compatibility at p<=k
 B=[]
 for i in range(k):
  r,m=0,1
  for p,M in tags:
   u,v=divmod(i,p-1);r,m=crt(r,m,p**u*(v+1),M)
  r,m=crt(r,m,i%N,N)
  B.append(r+L*i)
 # For T multiple of L, all small prime levels fixed. Avoid
 # incompatible CRT constraints by exact gcd testing and repairing.
 E=[(i,j) for i in range(k) for j in range(i+1,k)]
 # exploit compatible collisions rather than requiring distinct slopes.
 r,m=0,1
 zmin=10**6*max(B)//L+1
 for attempt in range(1,1500):
  z=r+max(0,(zmin-r+m-1)//m)*m
  T=L*z
  Z=[T*i+b for i,b in enumerate(B)]
  a,mod=0,1
  bad=None
  for i,j in E:
   d=Z[j]-Z[i];g=math.gcd(mod,d)
   if (a+Z[i])%g:
    bad=(i,j,d,g);break
   a,mod=crt(a,mod,-Z[i],d)
  if not bad:
   C=[mod+a+v for v in Z];K=math.lcm(*C)
   assert all((C[j]-C[i])>0 and C[i]%(C[j]-C[i])==0 for i,j in E)
   print(k,'attempt',attempt,'T bits',T.bit_length(),'label bits',max(C).bit_length(),'K bits',K.bit_length(),flush=True)
   return C,K
  # Move z by current step. Factor only the inconsistent gcd, find
  # prime not protected by previous CRT locks. Repair modulo prime, if
  # possible. If every residue bad, switch to direct random search.
  from sympy import factorint,isprime
  g=bad[3]
  for pp in primerange(2,k*(k-1)//2+1):
   while g%pp==0:g//=pp
  # Strip prime factors already locked.
  while math.gcd(g,m)>1:g//=math.gcd(g,m)
  p=next((int(p) for p in factorint(g,limit=10000) if p>k and m%int(p)),None)
  if p is None or not isprime(p):
   print(k,'locked conflict',attempt, bad[0],bad[1],g.bit_length(),flush=True);return None
  # select z value such that z_j-z_i is nonzero modulo p for ALL
  # edges whenever possible; p may be small enough that none exists.
  forb=set()
  for i,j in E:
   c=L*(j-i)%p
   if c:forb.add((-(B[j]-B[i])*pow(c,-1,p))%p)
  if len(forb)==p:
   print(k,'saturated prime',p,'attempt',attempt,flush=True);return None
  q=next(q for q in range(len(forb)+1) if q not in forb)
  r,m=crt(r,m,q,p)
 return None
for k in [8,12,20,32,50,63]:
 out=construct(k)
 if out:
  C,K=out
  if k==63:
   import json
   open('TemplateCompress63.json','w').write(json.dumps({'labels':C,'K':K}))

"""Exact CRT repair without factoring slope determinants.
This finds concrete templates but supplies no uniform worst-case
bound on sizes or on the number of rounds."""
import math,random,sys
from sympy import primerange
sys.set_int_max_str_digits(0)
def crt(a,m,b,n):
 g=math.gcd(m,n)
 if (b-a)%g:raise ValueError('incompatible')
 return (a+m*((b-a)//g*pow(m//g,-1,n//g)%(n//g)))%math.lcm(m,n),math.lcm(m,n)
def construct(k):
 ps=list(primerange(2,k+1))
 tags=[(p,p**(1+(k-1)//(p-1))) for p in ps]
 E=[(i,j) for i in range(k) for j in range(i+1,k)]
 N=math.prod(primerange(k+1,len(E)+1))
 L=math.prod(m for p,m in tags)*N
 B=[]
 for i in range(k):
  r,m=0,1
  for p,M in tags:
   u,v=divmod(i,p-1);r,m=crt(r,m,p**u*(v+1),M)
  r,m=crt(r,m,i%N,N)
  B.append(r+L*i)
 # all primes <= edge number guaranteed compatible
 r,m=0,1
 zmin=10**6*max(B)//L+1
 rng=random.Random(k)
 for attempt in range(1,300):
  z=r+max(0,(zmin-r+m-1)//m)*m
  T=L*z
  Z=[T*i+b for i,b in enumerate(B)]
  a,mod=0,1
  bad=None
  for i,j in E:
   d=Z[j]-Z[i];g=math.gcd(mod,d)
   if (a+Z[i])%g:
    bad=(i,j,g);break
   a,mod=crt(a,mod,-Z[i],d)
  if not bad:
   C=[mod+a+v for v in Z];K=math.lcm(*C)
   assert all(C[i]%(C[j]-C[i])==0 for i,j in E)
   print(k,'attempt',attempt,'T bits',T.bit_length(),'label bits',max(C).bit_length(),'K bits',K.bit_length(),flush=True)
   return C,K
  g=bad[2]
  while math.gcd(g,L)>1:g//=math.gcd(g,L)
  while math.gcd(g,m)>1:g//=math.gcd(g,m)
  if g==1:
   print(k,'locked conflict',attempt,flush=True);return
  for _ in range(100):
   q=rng.randrange(g)
   if all(math.gcd(g,L*q*(j-i)+B[j]-B[i])==1 for i,j in E):
    r,m=crt(r,m,q,g)
    break
  else:
   print(k,'repair failure',attempt,flush=True);return
  if attempt%10==0:print(k,'repair',attempt,'T bits',T.bit_length(),flush=True)
for k in [8,12,20,32,50,63]:
 out=construct(k)
 if out and k<=12:
  C,K=out
  import json
  open(f'TemplateCompress{k}.json','w').write(json.dumps({'labels':C,'K':K}))

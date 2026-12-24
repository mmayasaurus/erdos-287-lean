"""Batched product-tree gcd repair for Chen-style templates.
Exact arithmetic; a concrete finite construction, not a sieve bound."""
import math,random,sys,time
from gmpy2 import mpz,gcd,lcm,invert
from sympy import primerange
from functools import reduce
sys.set_int_max_str_digits(0)
def crt(a,m,b,n):
 g=gcd(m,n)
 assert (b-a)%g==0
 return (a+m*((b-a)//g*invert(m//g,n//g)%(n//g)))%lcm(m,n),lcm(m,n)
def gcd_collisions(ds):
 levels=[ds]
 while len(levels[-1])>1:
  p=levels[-1];levels.append([p[i]*p[i+1] if i+1<len(p) else p[i] for i in range(0,len(p),2)])
 R=levels[-1]
 for row in reversed(levels[:-1]):
  R=[R[i//2]%(v*v) for i,v in enumerate(row)]
 return [g for d,t in zip(ds,R) if (g:=gcd(d,t//d))!=1]
def construct(k):
 tags=[(p,p**(1+(k-1)//(p-1))) for p in primerange(2,k+1)]
 E=[(i,j) for i in range(k) for j in range(i+1,k)]
 N=math.prod(primerange(k+1,len(E)+1))
 L=mpz(math.prod(m for p,m in tags)*N)
 B=[]
 for i in range(k):
  r,m=mpz(0),mpz(1)
  for p,M in tags:
   u,v=divmod(i,p-1);r,m=crt(r,m,p**u*(v+1),M)
  r,m=crt(r,m,i%N,N)
  B.append(r+L*i)
 r,m=mpz(0),mpz(1)
 zmin=10**6*max(B)//L+1
 rng=random.Random(k)
 # Pre-lock only primes with large root coverage, reducing collision density
 # Use a threshold depending on k; avoid all roots for these primes.
 for p in primerange(len(E)+1, 50000):
  inv=[0]+[pow(int(L)*(j)%p,-1,p) for j in range(1,k)]
  bs=[int(b%p) for b in B]
  roots={(-(bs[j]-bs[i])*inv[j-i])%p for i,j in E}
  if len(roots)*5<p:continue
  q=next(q for q in range(len(roots)+1) if q not in roots)
  r,m=crt(r,m,q,p)
 print(k,"prelock bits",m.bit_length(),flush=True)
 t=time.monotonic()
 for attempt in range(1,500):
  z=r+max(0,(zmin-r+m-1)//m)*m
  T=L*z;Z=[T*i+b for i,b in enumerate(B)]
  ds=[];protected=L*m
  for i,j in E:
   d=Z[j]-Z[i]
   while (g:=gcd(d,protected))!=1:d//=g
   ds.append(d)
  G=gcd_collisions(ds)
  if not G:
   # Build the final generalized CRT by balanced tree.
   pairs=[(-Z[i]%(Z[j]-Z[i]), Z[j]-Z[i]) for i,j in E]
   while len(pairs)>1:
    pairs=[crt(*pairs[j],*pairs[j+1]) if j+1<len(pairs) else pairs[j] for j in range(0,len(pairs),2)]
   a,mod=pairs[0]
   C=[mod+a+v for v in Z]
   # Exact common multiple via balanced reduction.
   K=C[:]
   while len(K)>1:K=[lcm(K[j],K[j+1]) if j+1<len(K) else K[j] for j in range(0,len(K),2)]
   assert all(C[i]%(C[j]-C[i])==0 for i,j in E)
   print(k,'COMPLETE attempt',attempt,'T bits',T.bit_length(),'label bits',max(C).bit_length(),'K bits',K[0].bit_length(),'seconds',round(time.monotonic()-t,1),flush=True)
   return C,K[0],T,Z,a,mod
  for g in set(G):
   while (h:=gcd(g,m))!=1:g//=h
   if g==1:continue
   for _ in range(500):
    q=rng.randrange(g)
    if all(gcd(g,L*q*(j-i)+B[j]-B[i])==1 for i,j in E):
     r,m=crt(r,m,q,g);break
   else:raise RuntimeError("Could not find a new residue")
  print(k,'round',attempt,'collisions',len(G),'next T lower bits',m.bit_length(),'seconds',round(time.monotonic()-t,1),flush=True)
  import json
  open('TemplateSieveCheckpoint.json','w').write(json.dumps({'k':k,'r':str(r),'m':str(m),'round':attempt,'state':rng.getstate()}))
for k in [int(x) for x in sys.argv[1:]] or [63]:
 out=construct(k)
 if out:
  C,K,T,Z,a,mod=out
  import json
  open(f'TemplateTree{k}.json','w').write(json.dumps({'shift_hex':format(a+mod,'x'),'offsets_hex':[format(v,'x') for v in Z],'K_bits':K.bit_length(),'label_bits':max(C).bit_length(),'T_hex':format(T,'x')}))

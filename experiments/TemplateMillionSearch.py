"""Generate a clique using CRT with only incompatible collisions.
Two edges sharing a prime are compatible if their endpoints share
the same residue; that makes many three-edge collisions harmless."""
import math,random,sys,time
from gmpy2 import mpz,gcd,lcm,invert
from sympy import primerange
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
 for row in reversed(levels[:-1]):R=[R[i//2]%(v*v) for i,v in enumerate(row)]
 return [gcd(d,t//d) for d,t in zip(ds,R)]
def construct(k,cutoff):
 E=[(i,j) for i in range(k) for j in range(i+1,k)]
 tags=[(p,p**(1+(k-1)//(p-1))) for p in primerange(2,k+1)]
 N=math.prod(primerange(k+1,len(E)+1));L=mpz(math.prod(m for p,m in tags)*N)
 B=[]
 for i in range(k):
  r,m=mpz(0),mpz(1)
  for p,M in tags:
   u,v=divmod(i,p-1);r,m=crt(r,m,p**u*(v+1),M)
  r,m=crt(r,m,i%N,N);B.append(r+L*i)
 r,m=mpz(0),mpz(1);zmin=10**6*max(B)//L+1;rng=random.Random(k)
 # Lock low primes with any collision, not all roots.
 for p in primerange(len(E)+1,cutoff):
  inv=[0]+[pow(int(L*j%p),-1,p) for j in range(1,k)]
  bs=[int(b%p) for b in B]
  roots={}
  for i,j in E:
   q=(-(bs[j]-bs[i])*inv[j-i])%p
   roots[q]=roots.get(q,0)+1
  forbid={q for q,v in roots.items() if v>=2}
  if forbid:
   q=next(q for q in range(len(forbid)+1) if q not in forbid)
   # A prime with a single edge root might still divide this
   # edge to high powers, but is absent from all others.
   r,m=crt(r,m,q,p)
 print('prelock',cutoff,'bits',m.bit_length(),flush=True)
 t=time.monotonic()
 # Screen only new conflict primes beyond the CRT lock. For each
 # p compute all conflicting roots in z, choose z=r+m*j with
 # least expected unresolved pairs over a few hundred j.
 sieve=[]
 for p in primerange(cutoff,100000):
  if m%p==0:continue
  inv=[0]+[pow(int(L*j%p),-1,p) for j in range(1,k)]
  bs=[int(b%p) for b in B]
  roots={}
  for i,j in E:
   q=(-(bs[j]-bs[i])*inv[j-i])%p
   v=(int(L%p)*q*i+bs[i])%p
   roots.setdefault(q,set()).add(v)
  bad=[q for q,vs in roots.items() if len(vs)>1]
  if bad:sieve.append((p,bad))
 print('sieve primes',len(sieve),flush=True)
 start=1
 import os,json
 if os.path.exists("TemplateMillionCheckpoint.json"):
  cp=json.load(open("TemplateMillionCheckpoint.json"));r,m=mpz(cp["r"]),mpz(cp["m"]);start=cp["round"]+1
  a,b,c=cp["state"];rng.setstate((a,tuple(b),c));print("resume round",start,flush=True)
 for attempt in range(start,start+100):
  z=r+max(0,(zmin-r+m-1)//m)*m
  # Find a low-conflict representative without growing the locks.
  import numpy as np
  scores=np.zeros(1048576,dtype=np.uint16)
  for p,bad in sieve:
   if m%p==0:continue
   im=pow(int(m%p),-1,p);rz=int(z%p)
   for q in bad:
    j=(q-rz)*im%p
    scores[j::p]+=1
  best=int(scores.argmin())
  z+=m*best
  print('screen score',scores[best], 'choice',best,flush=True)
  T=L*z;Z=[T*i+b for i,b in enumerate(B)]
  ds=[];protected=L*m
  for i,j in E:
   d=Z[j]-Z[i]
   while (g:=gcd(d,protected))!=1:d//=g
   ds.append(d)
  gs=gcd_collisions(ds)
  ids=[i for i,g in enumerate(gs) if g!=1]
  G=[]
  for i in ids:
   a,b=E[i]
   for j in ids:
    if j<=i:continue
    c,d=E[j];g=gcd(gs[i],gs[j])
    if g!=1 and (Z[a]-Z[c])%g!=0:G.append(g)
  if not G:
   pairs=[(-Z[i]%(Z[j]-Z[i]), Z[j]-Z[i]) for i,j in E]
   while len(pairs)>1:pairs=[crt(*pairs[j],*pairs[j+1]) if j+1<len(pairs) else pairs[j] for j in range(0,len(pairs),2)]
   a,mod=pairs[0];C=[mod+a+v for v in Z]
   assert all(C[i]%(C[j]-C[i])==0 for i,j in E)
   # K upper bound by product -- avoid massive lcm output.
   print('COMPLETE',k,'T bits',T.bit_length(),'label bits',max(C).bit_length(),'K product bound bits',k*max(C).bit_length(),flush=True)
   import json
   open('TemplateMillion63.json','w').write(json.dumps({'shift_hex':format(a+mod,'x'),'offsets_hex':[format(v,'x') for v in Z],'label_bits':max(C).bit_length(),'K_upper_bits':k*max(C).bit_length()}))
   return
  for g in set(G):
   while (h:=gcd(g,m))!=1:g//=h
   if g==1:continue
   for _ in range(500):
    q=rng.randrange(g)
    if all(gcd(g,L*q*(j-i)+B[j]-B[i])==1 for i,j in E):
     r,m=crt(r,m,q,g);break
   else:raise RuntimeError("Could not repair")
  print('round',attempt,'incompatible',len(G),'bits',m.bit_length(),'secs',round(time.monotonic()-t,1),flush=True)
  import json
  open('TemplateMillionCheckpoint.json','w').write(json.dumps({'r':str(r),'m':str(m),'round':attempt,'state':rng.getstate()}))
construct(63,int(sys.argv[1]))

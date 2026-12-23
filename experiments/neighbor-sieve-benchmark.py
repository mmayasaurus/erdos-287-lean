import math,json,time,gmpy2 as g
from sympy import primerange
j=json.load(open('w130_reuse_hit.json'));p=(j['t']<<j['m'])+1;t=j['t'];s=1<<j['m']
P=list(primerange(411,15000))
C=[]
for a in range(1,2651):
 for b in (a-1,a+1):
  if b and t*a%b==0:
   q=(t*a//b)*s+1
   # b*q - a*p = b-a
   C.append((a,b,g.mpz(q)))
a0=time.monotonic();old=[all(q%r for r in P) for _,_,q in C];a1=time.monotonic()
R=[(r,int(p%r)) for r in P]
new=[all((q%r!=0) if b%r==0 else ((a*pr+b-a)%r!=0) for r,pr in R) for a,b,q in C];a2=time.monotonic()
assert old==new
print('neighbors',len(C),'survivors',sum(old),'direct',a1-a0,'small residue',a2-a1,'speedup',(a1-a0)/(a2-a1),flush=True)

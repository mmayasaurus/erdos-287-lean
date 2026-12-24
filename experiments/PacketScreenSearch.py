"""Screen out easy exclusions before testing full binary-row coupling.
Require actual endpoints to survive; known empty large-prime rows and
prime-power singleton closure, gap propagation, exact harmonic mass
upper bound. Compare then with sharper binary packet restrictions."""
from fractions import Fraction as F
from math import lcm,isqrt
from sympy import primerange
from PacketConflictExperiment import patterns
from collections import Counter
def base(a,b):
 Z=set();levels=[]
 for p in primerange(2,b+1):
  q=p
  while q<=b:
   L=set(range((a+q-1)//q*q,b+1,q))
   if L:levels.append(L)
   q*=p
 # exact large prime empty rows, not merely singleton
 rows=[]
 for p in primerange(isqrt(b)+1,b+1):
  lo=(a+p-1)//p;hi=b//p
  if lo>hi or hi-lo>=17:continue
  A=lcm(*range(lo,hi+1));v=[0]
  for j in range(lo,hi+1):v+=[x+A//j for x in v]
  z=[i for i,x in enumerate(v) if x%p==0]
  if len(z)==1:Z.update(p*j for j in range(lo,hi+1))
  elif len(z)==2:
   P={p*(lo+i) for i in range(hi-lo+1) if z[1]>>i&1}
   rows.append((P,{p*j for j in range(lo,hi+1)}-P))
 while True:
  old=len(Z)
  for L in levels:
   rem=L-Z
   if len(rem)==1:Z|=rem
  if len(Z)==old:break
 if a in Z or b in Z:return 'endpoints'
 if any(d+1 in Z for d in Z):return 'adjacent'
 full=sum((F(1,d) for d in range(a,b+1) if d not in Z),F())
 if full<1:return 'mass'
 return Z,rows,levels,full
def sharpen(a,b,data):
 Z,rows,levels,full=data
 Z=Z.copy()
 for P,N in rows:Z|=N
 R={a,b}
 while True:
  old=(len(Z),len(R))
  R|={d+e for d in Z for e in [-1,1] if a<=d+e<=b}
  for P,N in rows:
   if P&R:R|=P
   if P&Z:Z|=P
  for L in levels:
   rem=L-Z
   if len(rem)==1:Z|=rem
  if R&Z:return 'binary-conflict',len(rows),sorted(R&Z)[:4]
  if old==(len(Z),len(R)):break
 U=sum((F(1,d) for d in range(a,b+1) if d not in Z),F())
 if U<1:return 'binary-mass',len(rows),float(full),float(U)
 return 'pass',len(rows),float(U),len(R)
if __name__=='__main__':
 import sys
 lo,hi,step=map(int,sys.argv[1:]);s=Counter();n=0
 for a in range(lo,hi,step):
  for b in range(round(2.7*a),round(4.0*a),max(1,a//15)):
   n+=1
   # immediate endpoint primality screening from factorization
   r=base(a,b)
   if isinstance(r,str):s[r]+=1;continue
   t=sharpen(a,b,r);s[t[0]]+=1
   if t[0]!='pass':print('NEW',a,b,t,flush=True)
  if a%7==0:print(a,n,s,flush=True)
 print('FINAL',n,s)

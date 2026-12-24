"""After collapsing exact binary prime rows, impose a second modular
constraint on the compressed rational contributions. Gap clauses use
original adjacent sites. Check finite small moduli via bitset DP, keeping
remaining nonpacket sites free; this is only a necessary test."""
from PacketConflictExperiment import patterns
from sympy import primerange
from math import lcm,isqrt
from fractions import Fraction as F
import sys
def check(a,b):
 rows={};zero=set();packet={}
 for p in primerange(isqrt(b)+1,b+1):
  lo=(a+p-1)//p;hi=b//p
  if lo>hi:continue
  P=patterns(p,lo,hi)
  if P is None:continue
  rows[p]=sum((F(1,p*j) for j in P),F())
  for j in range(lo,hi+1):
   if j in P:packet[p*j]=p
   else:zero.add(p*j)
 if any(d+1 in zero for d in zero):return
 forced={packet[x] for d in zero for x in (d-1,d+1) if x in packet}
 free=[d for d in range(a,b+1) if d not in zero and d not in packet]
 # If an absent site neighbors a free site, that free site is mandatory.
 ffree={x for d in zero for x in (d-1,d+1) if x in free}
 D=lcm(*(list(free)+[r.denominator for r in rows.values()]))
 T=D-sum(D//d for d in ffree)-sum(int(D*rows[p]) for p in forced)
 W=[D//d for d in free if d not in ffree]+[int(D*r) for p,r in rows.items() if p not in forced]
 # only rows whose omitted sites or forced packets produce improved residue test
 mods=[]
 for p in primerange(2,100):
  q=p
  while D%q==0 and q<=250000:
   mods.append(q);q*=p
 for q in mods:
  if q<2:continue
  target=T%q
  mask=(1<<q)-1;state=1
  for w in W:
   s=w%q
   if s:state|=((state<<s)|(state>>(q-s)))&mask
   if state==mask:break
  if not state>>target&1:
   # Compare against independent free selection of all packet member sites,
   # same forced/absent facts, common denominator for both.
   DL=lcm(D,*packet)
   factor=DL//D
   q2=q*factor
   if q2>250000:continue
   target2=(DL-sum(DL//d for d in ffree)-sum(DL//d for d,p in packet.items() if p in forced))%q2
   W2=[DL//d for d in free if d not in ffree]+[DL//d for d,p in packet.items() if p not in forced]
   mask2=(1<<q2)-1;state2=1
   for w in W2:
    sh=w%q2
    if sh:state2|=((state2<<sh)|(state2>>(q2-sh)))&mask2
    if state2==mask2:break
   if state2>>target2&1:return dict(a=a,b=b,mod=q,target=target,rows=len(rows),forced=len(forced),forced_free=len(ffree),original_mod=q2)
if __name__=='__main__':
 lo,hi,step=map(int,sys.argv[1:]);n=h=0
 for a in range(lo,hi,step):
  for b in range(round(2.7*a),round(3.1*a),max(1,a//50)):
   n+=1;r=check(a,b)
   if r:h+=1;print('HIT',r,flush=True)
  if n%20==0:print('progress',a,n,h,flush=True)
 print('total',n,h)

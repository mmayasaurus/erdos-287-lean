"""Exact lower bound from a matching of gap edges that avoid R,
plus one additional count if equality forces an omitted site on."""
from PacketConflictExperiment import patterns
from sympy import primerange
from math import isqrt
from collections import Counter
def probe(a,b):
 S={a,b};Z=set()
 for p in primerange(isqrt(b)+1,b+1):
  lo=(a+p-1)//p;hi=b//p
  if lo>hi:continue
  P=patterns(p,lo,hi)
  if P is None:continue
  Z|={p*j for j in range(lo,hi+1) if j not in P}
 for p in [2,3,5,7]:
  # recursively delete unique remaining sites at all levels
  q=p;levels=[]
  while q<=b:levels.append(q);q*=p
  for q in reversed(levels):
   L={d for d in range((a+q-1)//q*q,b+1,q) if d not in Z}
   if len(L)==1:Z|=L
 S|={d+e for d in Z for e in (-1,1) if a<=d+e<=b}
 if S&Z:return 'direct'
 # close two-pattern ties
 for p in primerange(isqrt(b)+1,b+1):
  lo=(a+p-1)//p;hi=b//p
  if lo>hi:continue
  P=patterns(p,lo,hi)
  if P is None:continue
  row={p*j for j in P}
  if row&S:S|=row
 if S&Z:return 'direct'
 R=S.copy()
 E=[];d=a
 while d<b:
  if d in R or d+1 in R:d+=1
  else:E.append(d);d+=2
 U=set(range(a,b+1))-R-{x for n in E for x in [n,n+1]}
 Z|=U
 length=len(R)+len(E);steps=0
 while True:
  old=(len(R),len(Z));steps+=1
  R|={d+e for d in Z for e in (-1,1) if a<=d+e<=b}
  for n in E:
   if n in R:Z.add(n+1)
   if n+1 in R:Z.add(n)
  if R&Z:return ('saturated',length,steps,min(R&Z))
  if (len(R),len(Z))==old:return 'pass'
if __name__=='__main__':
 s=Counter();examples=[]
 for a in range(100,1801,37):
  for b in range(round(2.2*a),round(3.1*a),max(1,a//12)):
   r=probe(a,b);s[r if isinstance(r,str) else r[0]]+=1
   if not isinstance(r,str) and len(examples)<20:examples.append((a,b,r))
 print(s,examples)

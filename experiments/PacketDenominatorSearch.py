"""Collapse binary rows into exact rational packet weights.
Check if the remaining denominators can clear the reduced packet denominators.
If a prime-power valuation uniquely occurs among packet weights, that packet is forbidden.
"""
from PacketConflictExperiment import patterns
from sympy import primerange
from math import lcm,isqrt
from fractions import Fraction as F
from collections import defaultdict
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
 free=[d for d in range(a,b+1) if d not in zero and d not in packet]
 D=lcm(*free)
 forced={packet[x] for d in zero for x in (d-1,d+1) if x in packet}
 # reduce remaining packet denominator, removing forbidden packets iteratively
 active=set(rows);removed=[]
 while True:
  bad=[]
  for p in active:
   L=lcm(D,*(rows[q].denominator for q in active if q!=p))
   if L%rows[p].denominator:bad.append(p)
  if not bad:break
  for p in bad:
   if p in forced:return dict(a=a,b=b,type='forced-denominator',p=p,forced=sorted(forced),removed=removed,packet=str(rows[p]))
   for d,q in packet.items():
    if p==q:zero.add(d)
   active.remove(p);removed.append(p)
  if any(d+1 in zero for d in zero):return dict(a=a,b=b,type='adjacent-new',removed=removed)
  forced|={packet[x] for d in zero for x in (d-1,d+1) if x in packet and packet[x] in active}
 # rational exact target: residual sum 1-packet sum must have denominator dividing D.
 # Enumerate only small active optional sets and compute possible residual numerator.
 optional=list(active-forced)
 if len(optional)>14:return
 f=sum((rows[p] for p in forced),F());v=[F(0)]
 for p in optional:v += [x+rows[p] for x in v]
 survivors=[x for x in v if (1-f-x).denominator and D%(1-f-x).denominator==0]
 if not survivors:return dict(a=a,b=b,type='no-residue',rows=len(rows),forced=sorted(forced),removed=removed)
 # residual mass cap: exact packet maximum + full free mass. Distinguish benefit over raw cap.
 raw=sum(rows.values(),F())+sum((F(1,d) for d in free),F())
 cap=f+max(survivors)+sum((F(1,d) for d in free),F())
 if raw>=1>cap:return dict(a=a,b=b,type='mass-residue',raw=float(raw),cap=float(cap),rows=len(rows),forced=sorted(forced),removed=removed)
if __name__=='__main__':
 lo,hi,step=map(int,sys.argv[1:]);count=hits=0
 for a in range(lo,hi,step):
  for b in range(round(2.7*a),round(3.1*a),max(1,a//50)):
   count+=1;r=check(a,b)
   if r:hits+=1;print('HIT',r,flush=True)
  if count%20==0:print('progress',a,count,hits,flush=True)
 print('total',count,hits)

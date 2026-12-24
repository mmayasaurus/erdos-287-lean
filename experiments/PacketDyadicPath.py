"""Exact path automaton modulo powers of 2, with enumeration of binary
packet variables. Uses original denominator weights, so it imposes
all within-interval no-adjacent-omission clauses, not just arc consistency.
No endpoint or empty-row constraints, for comparison."""
from PacketConflictExperiment import patterns
from math import isqrt
from sympy import primerange
from collections import Counter
import sys
def check(a,b):
 P=1<<(b.bit_length()-1)
 # LCM odd part is invertible modulo P, so scale all weights by it.
 W=[]
 for d in range(a,b+1):
  h=d&-d;u=d//h
  W.append((P//h)*pow(u,-1,P)%P)
 mask=(1<<P)-1
 def path(fixed):
  inc=1;exc=0
  for d,w in zip(range(a,b+1),W):
   C=inc|exc
   inc,exc=(((C<<w)|(C>>(P-w)))&mask if fixed.get(d,1)!=0 else 0,
            inc if fixed.get(d,0)!=1 else 0)
   if not (inc|exc):return False
  return bool((inc|exc)&1)
 if not path({}):return 'base'
 rows=[];zeros={}
 for p in primerange(isqrt(b)+1,b+1):
  lo=(a+p-1)//p;hi=b//p
  if lo>hi:continue
  pat=patterns(p,lo,hi)
  if pat is None:continue
  rows.append([p*j for j in pat])
  zeros.update({p*j:0 for j in range(lo,hi+1) if j not in pat})
 if not rows:return 'norow'
 if len(rows)>15:return 'many'
 if not path(zeros):return 'zero'
 for t in range(1<<len(rows)):
  f=dict(zeros)
  for i,ds in enumerate(rows):
   f.update({d:(t>>i)&1 for d in ds})
  if path(f):return 'pass'
 return ('new',a,b,len(rows),P)
if __name__=='__main__':
 lo,hi,step=map(int,sys.argv[1:]);s=Counter()
 for a in range(lo,hi,step):
  for b in range(round(2.1*a),round(3.2*a),max(1,a//15)):
   r=check(a,b);key=r if isinstance(r,str) else r[0];s[key]+=1
   if key=='new':print('HIT',r,flush=True)
  print(a,s,flush=True)
 print('FINAL',s)

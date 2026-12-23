"""Compare exact two-layer p-adic relaxations in admissible larger intervals.
DP state is previous-gap flag and residue modulo 36; no enumeration."""
from math import lcm
from collections import Counter
def calc(a,b):
 L=lcm(*range(a,b+1));w=[L//d%36 for d in range(a,b+1)]
 if L%36:return None
 def rot(x,w):return ((x<<w)|(x>>(36-w)))&((1<<36)-1)
 x0=0;x1=1<<w[0]
 for v in w[1:-1]:
  x0,x1=x1,rot(x0|x1,v)
 x=rot(x0|x1,w[-1])
 return [any(x>>i&1 for i in range(0,36,r)) for r in [6,12,18,36]]
for n in (100,1000,10000):
 c=Counter();examples=[]
 for b in range(n,2*n, max(1,n//100)):
  for f in (0.14,.2,.25,.3,.35):
   a=max(2,int(b*f))
   r=calc(a,b)
   if r is not None:
    c['total']+=1
    if r[1] and r[2]:
     c['separate possible']+=1
     if not r[3]:c['extra joint']+=1;examples.append((a,b))
 print(n,dict(c),examples[:5],flush=True)

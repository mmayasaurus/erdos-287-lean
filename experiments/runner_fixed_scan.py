from fractions import Fraction as F
from math import lcm
from itertools import combinations
def mn(a,b):return sum((F(1,d) for d in range(a,b,2)),F())+F(1,b)
def inc(a,b):
 if b-a<2:return None
 return F(1,b-1) if (b-a)%2==0 else F(1,(b-2)*(b-1))
def scan():
 for a in range(2,251):
  for b in range(max(a+2,5*a),8*a+1):
   Z=set()
   for p in (2,3,5,7,11,13,17,19,23,29,31):
    h=p
    while p*h<=b:h*=p
    k=b//h
    A=lcm(*range(1,k+1))
    if sum(A//d for d in range(1,k+1))<p:Z.update(range(h,b+1,h))
   Z={n for n in Z if a<=n<=b}
   if a in Z or b in Z or any(d+1 in Z for d in Z):continue
   R=sorted({a,b}|{n+e for n in Z for e in (-1,1)})
   # Omitted midpoint segments disallow non-greedy alternatives.
   increments=[inc(l,r) for l,r in zip(R,R[1:]) if r-l>=2 and not(r-l==2 and l+1 in Z)]
   if not increments:continue
   c=min(increments)
   greedy=[d for l,r in zip(R,R[1:]) for d in range(l,r,2)]+[b]
   m0=sum(1/d for d in greedy)
   if m0<1<m0+float(c):
    m=sum((F(1,d) for d in greedy),F())
    if m<1<m+c and m+min(inc(l,r) for l,r in zip(R,R[1:]) if r-l>=2)<=1:
     print('HIT',a,b,'absences',sorted(Z),'anchors',R,'low',float(m),'high',float(m+c),flush=True)
     return
 print('no hit')
scan()

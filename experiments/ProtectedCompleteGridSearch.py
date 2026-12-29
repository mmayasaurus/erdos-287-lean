from fractions import Fraction
from collections import defaultdict
from math import gcd,lcm
from sympy import factorint
for a,M,B in [(50,350,260),(100,730,600),(100,730,550),(200,1400,1100)]:
 blocked={x for x in range(a,M+1) if max(p**k for p,k in factorint(x).items())>B}
 if a in blocked or M in blocked or any(x+1 in blocked for x in blocked):continue
 values=[x for x in range(a+2-(a%2),M,2) if not {x-1,x,x+1}&blocked]
 bins=defaultdict(list)
 for i,x in enumerate(values):
  for y in values[i+1:]:
   bins[Fraction(y-x,x*y)].append((x,y))
 rows=[(w,ps) for w,ps in bins.items() if len(ps)>=2]
 best=None
 for i,(w,ps) in enumerate(rows):
  for z,qs in rows[i+1:]:
   L=lcm(w.denominator,z.denominator)
   u,v=int(w*L),int(z*L)
   g=gcd(u,v);u//=g;v//=g
   if u==1 or v==1 or len(ps)<v-1 or len(qs)<u-1:continue
   used=set();first=[];second=[]
   for group,ls in [(ps,first),(qs,second)]:
    for x,y in group:
     if x not in used and y not in used:ls.append((x,y));used|={x,y}
   if len(first)<v-1 or len(second)<u-1:continue
   trim=(u-1)*(v-1); width=u*len(first)+v*len(second)-2*trim
   if best is None or width>best[0]:
    best=(width,w,z,u,v,first,second,trim,g,L)
 print(a,M,B,'blocked',sorted(blocked),'best',best,flush=True)
 if best and best[0]>=10:break

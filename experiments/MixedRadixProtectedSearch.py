from sympy import divisors,factorint
from fractions import Fraction
best=None
for a,M,B in [(100,730,600),(100,730,650),(150,1000,800),(100,700,550),(150,1050,900),(200,1400,1100)]:
 blocked={i for i in range(a,M+1) if max(p**k for p,k in factorint(i).items())>B}
 if a in blocked or M in blocked or any(i+1 in blocked for i in blocked):continue
 for D in [7560,10080,15120,25200,27720,45360,55440,83160,110880,166320,277200,332640,720720,1441440,2162160]:
  ds=[d for d in divisors(D) if d%2==0 and a<d<M and not {d-1,d,d+1}&blocked]
  pairs=sorted((D//x-D//y,x,y) for i,x in enumerate(ds) for y in ds[i+1:])
  for unit in [1,2,3,4,5,6,10,12,15,20,30,60]:
   p=[(w//unit,x,y) for w,x,y in pairs if w%unit==0]
   u=set();span=0;choice=[]
   for w,x,y in p:
    if w>span+1:break
    if x in u or y in u:continue
    choice.append((w,x,y));u|={x,y};span+=w
   if len(choice)>=4 and (best is None or span>best[0]):
    best=(span,D,unit,a,M,B,choice,sorted(blocked))
print(best)

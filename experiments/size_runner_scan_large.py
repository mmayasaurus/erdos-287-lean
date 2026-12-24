from fractions import Fraction as Q
from math import lcm
def bounds(a,b,n):
 L=b-a;k=n-1;two=L-k;one=2*k-L
 mn=sum((Q(1,min(a+2*i,b-(k-i))) for i in range(n)),Q())
 mx=sum((Q(1,max(a+i,b-2*(k-i))) for i in range(n)),Q())
 if two and one:
  x=a+2*two-1
  y=a+one
  return mn,mx,Q(1,x*(x+1)),Q(1,y*(y+1))
 return mn,mx,None,None
# exact runner-up at the unique boundary of the extremal word.
# All non-extremal paths must cross that boundary at a changed index.
def scan():
 for a in range(15,200):
  for b in range(2*a,min(8*a,1200)+1):
   low=(b-a+1)//2+1;hi=b-a+1
   def mass(n,upper=False):
    k=n-1
    return sum(1/(max(a+i,b-2*(k-i)) if upper else min(a+2*i,b-(k-i))) for i in range(n))
   if mass(hi)<1 or mass(low)>1:continue
   l,r=low,hi
   while l<r:
    n=(l+r+1)//2
    if mass(n)<=1:l=n
    else:r=n-1
   t=l
   l,r=low,hi
   while l<r:
    n=(l+r)//2
    if mass(n,True)>=1:r=n
    else:l=n+1
   if l!=t:continue
   n=l
   mn,mx,dl,du=bounds(a,b,n)
   if dl is None:continue
   # seek an example where isolation 1/b² cannot exclude but sharp one can
   if mn<1<mx and ((Q(1,b*b)<=1-mn<dl) or (Q(1,b*b)<=mx-1<du)):
    print('HIT',a,b,n,float(mn),float(mx),float(dl),float(du),flush=True);return
  if a%20==0:print('progress',a,flush=True)
scan()

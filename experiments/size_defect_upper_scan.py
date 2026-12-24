from fractions import Fraction as Q
for a in range(5,200):
 for b in range(2*a, min(8*a,1200)+1):
  low=(b-a+1)//2+1;high=b-a+1
  def mass(n,upper=False):
   f=max if upper else min
   return sum(1/f(a+i if upper else a+2*i,b-(2 if upper else 1)*(n-1-i)) for i in range(n))
  if mass(high)<1 or mass(low)>1:continue
  l,r=low,high
  while l<r:
   mid=(l+r)//2
   if mass(mid,True)>=1:r=mid
   else:l=mid+1
  n=l
  if n<high and 0<mass(n,True)-1<1/(b*b) and mass(n+1)>1:
   lo=sum(Q(1,max(a+i,b-2*(n-1-i))) for i in range(n))
   hi=sum(Q(1,min(a+2*i,b-(n-i))) for i in range(n+1))
   if 0<lo-1<Q(1,b*b) and hi>1:
    print('HIT',a,b,n,float(lo),float(lo-Q(1,b*b)),float(hi),flush=True);quit()
 if a%20==0:print('progress',a,flush=True)

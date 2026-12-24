from fractions import Fraction as Q
def scan():
 for a in range(2,251):
  for b in range(2*a, min(8*a,1200)+1):
   low=(b-a+1)//2+1
   high=b-a+1
   def mass(n,upper=False):
    f=max if upper else min
    return sum(1/f(a+i if upper else a+2*i,b-(2 if upper else 1)*(n-1-i)) for i in range(n))
   if mass(high)<1 or mass(low)>1:continue
   l,r=low,high
   while l<r:
    mid=(l+r+1)//2
    if mass(mid)<=1:l=mid
    else:r=mid-1
   n=l
   if 0<1-mass(n)<1/(b*b) and (n==low or mass(n-1,True)<1):
    m=sum(Q(1,min(a+2*i,b-(n-1-i))) for i in range(n))
    hi=sum(Q(1,max(a+i,b-2*(n-2-i))) for i in range(n-1)) if n>low else Q(0)
    if m<1<m+Q(1,b*b) and hi<1:
     print('HIT',a,b,n,float(m),float(m+Q(1,b*b)),float(hi),flush=True)
     return
  if a%20==0:print('progress',a,flush=True)
scan()

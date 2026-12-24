from fractions import Fraction as Q
from math import comb
for a in range(50,150):
 for b in range(2*a+1,min(8*a,900)+1):
  k=(b-a+1)//2
  while k<=b-a:
   f=[min(a+2*i,b-(k-i)) for i in range(k+1)]
   m=sum(1/d for d in f)
   if m>=1:break
   delta=1-m
   budget=int(delta*(b-1)*(b-2))
   if 2<=budget<=12 and comb(k,b-a-k)>1000000000000000000000:
    mf=sum(Q(1,d) for d in f)
    bud=int((1-mf)*(b-1)*(b-2))
    if bud>12:continue
    def walk(i,prev,slack,s):
     if i==len(f):return [(prev,s)]
     out=[]
     for x in (prev+1,prev+2):
      if 0<=f[i]-x<=slack:out+=walk(i+1,x,slack-(f[i]-x),s+Q(1,x))
     return out
    r=[s for e,s in walk(1,a,bud,Q(1,a)) if e==b]
    if r and 1 not in r:
     print('HIT',a,b,k+1,comb(k,b-a-k),bud,len(r),str(mf),flush=True);quit()
   k+=1
 if a%10==0:print('progress',a,flush=True)

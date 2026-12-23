from math import lcm
from time import perf_counter
def envelopes(p,k):
 D=lcm(*range(1,k+1))
 T={(0,0):(0,0)}
 for j in range(k,0,-1):
  w=D//j
  B=T.copy()
  for (r,s),(l,u) in T.items():
   t=((r+w)%p,s+1)
   a,b=B.get(t,(l+w,u+w))
   B[t]=(min(a,l+w),max(b,u+w))
  T=B
 return D,{s:x for (r,s),x in T.items() if r==0},len(T)
for p,k in [(31,8),(449,36),(1409,48),(5003,64)]:
 t=perf_counter();D,R,n=envelopes(p,k)
 tight=sum(l>sum(D//j for j in range(k-s+1,k+1)) or u<sum(D//j for j in range(1,s+1)) for s,(l,u) in R.items() if s)
 unique=sum(l==u for s,(l,u) in R.items() if s)
 print(p,k,"cells",n,"classes",len(R),"tight",tight,"unique",unique,"seconds",round(perf_counter()-t,3),flush=True)
 if p==31:assert R[5]==(1023,1023)

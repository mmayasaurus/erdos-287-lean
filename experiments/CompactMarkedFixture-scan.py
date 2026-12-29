import math,itertools
from collections import defaultdict
a,M=350,1600
def isp(p):return p>1 and all(p%d for d in range(2,math.isqrt(p)+1))
R=defaultdict(list);Z=defaultdict(list)
for p in range(2,M+1):
 if not isp(p):continue
 e=1
 while p**(e+1)<=M:e+=1
 q=p**e
 U=list(range((a+q-1)//q,M//q+1))
 if not U or len(U)>20:continue
 C=math.lcm(*U); w=[C//j for j in U]
 zero=set()
 for k in range(1,1<<len(U)):
  if sum(w[i] for i in range(len(U)) if k>>i&1)%p==0:
   zero.update(U[i] for i in range(len(U)) if k>>i&1)
 for j in U:
  if j not in zero:R[q*j].append((p,e,j))
  if not zero:Z[q*j].append((p,e,j))
edges=[]
for x in range(a,M):
 for p,e,k in R[x]:
  for q,f,l in R[x+1]:
   if not Z[x] or not Z[x+1]:edges.append((x,p,e,k,q,f,l))
print('new',edges)
print('contacts',sum(len(R[x])*len(R[x+1]) for x in range(a,M)),sum(len(Z[x])*len(Z[x+1]) for x in range(a,M)))

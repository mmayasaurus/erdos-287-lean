from sympy import primerange
from collections import Counter
from functools import lru_cache
@lru_cache(None)
def getrows(M,A,cap=12):
 rows=[]
 for p in primerange(2,M+1):
  q=p
  while q*p<=M:q*=p
  sites=list(range(((A+q-1)//q)*q,M+1,q))
  if not sites or len(sites)>cap:continue
  weights=[pow(d//q,-1,p) for d in sites]
  masks=[m for m in range(1<<len(sites)) if sum(w for i,w in enumerate(weights) if m>>i&1)%p==0]
  rows.append((p,sites,masks))
 return rows

def propagate(M,A,rows):
 known={A:1,M:1}
 rounds=0
 while True:
  rounds+=1;changed=False
  for p,s,ms in rows:
   nm=[m for m in ms if all((m>>i&1)==known[d] for i,d in enumerate(s) if d in known)]
   if not nm:return 'row',rounds
   z=0;u=(1<<len(s))-1
   for m in nm:z|=m;u&=m
   for i,d in enumerate(s):
    v=1 if u>>i&1 else 0 if not(z>>i&1) else None
    if v is None:continue
    if d in known and known[d]!=v:return 'conflict',rounds
    if d not in known:known[d]=v;changed=True
  for d,v in list(known.items()):
   if v:continue
   for x in (d-1,d+1):
    if A<=x<=M:
     if x in known and not known[x]:return 'gap',rounds
     if x not in known:known[x]=1;changed=True
  if not changed:return 'survive',rounds

for M in (100,300,1000,3000):
 result=Counter();example=None
 for A in range((M+6)//7,(M+2)//3,max(1,M//100)):
  rr=getrows(M,A)
  fixed=[r for r in rr if len(r[2])==1]
  f=propagate(M,A,fixed)
  allr=propagate(M,A,rr)
  result[(f[0]=='survive',allr[0]=='survive')]+=1
  if f[0]=='survive' and allr[0]!='survive':example=(A,M,allr)
 print(M,dict(result),'improvement example',example,flush=True)

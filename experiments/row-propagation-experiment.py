from sympy import primerange
from collections import defaultdict
from itertools import product
# Include empty-only prime rows and use both gap and exact residues.
# Propagate site states from every row and from adjacent omitted partners.
def solve(M,A,cap=16):
 rows=[];known={A:1,M:1};inc=defaultdict(list);fixed=0
 for p in primerange(2,M+1):
  q=p
  while q*p<=M:q*=p
  sites=list(range(((A+q-1)//q)*q,M+1,q))
  if not sites or len(sites)>cap:continue
  cs=[d//q for d in sites]
  weights=[pow(c,-1,p) for c in cs]
  masks=[m for m in range(1<<len(sites)) if sum(w for i,w in enumerate(weights) if m>>i&1)%p==0]
  rid=len(rows);rows.append([p,sites,masks])
  for j,d in enumerate(sites):inc[d].append((rid,j))
  if len(masks)==1:fixed+=len(sites)
 rounds=0;deduced=0
 while True:
  rounds+=1;changed=False
  for p,s,ms in rows:
   nm=[m for m in ms if all((m>>i&1)==known[d] for i,d in enumerate(s) if d in known)]
   if not nm:return 'row',rounds,len(known),len(rows),fixed,deduced
   ms[:]=nm
   z=0;u=(1<<len(s))-1
   for m in ms:z|=m;u&=m
   for i,d in enumerate(s):
    val=1 if u>>i&1 else 0 if not(z>>i&1) else None
    if val is None:continue
    if d in known and known[d]!=val:return 'conflict',rounds,len(known),len(rows),fixed,deduced
    if d not in known:known[d]=val;deduced+=1;changed=True
  for d,v in list(known.items()):
   if v:continue
   for x in (d-1,d+1):
    if A<=x<=M:
     if x in known and not known[x]:return 'gap',rounds,len(known),len(rows),fixed,deduced
     if x not in known:known[x]=1;deduced+=1;changed=True
  if not changed:return 'survive',rounds,len(known),len(rows),fixed,deduced
if __name__=='__main__':
 from collections import Counter
 for M in (100,300,1000,3000,10000):
  c=Counter();maxr=0
  for A in range((M+6)//7,(M+2)//3,max(1,M//100)):
   r=solve(M,A);c[r[0]]+=1;maxr=max(maxr,r[1])
  print(M,dict(c),'max rounds',maxr,flush=True)

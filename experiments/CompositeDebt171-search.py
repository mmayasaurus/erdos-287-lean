from scipy.optimize import linprog
import numpy as np
from scipy.sparse import lil_matrix
from fractions import Fraction as F
from math import lcm
import json,random
a,b=26,171
random.seed(287)
groups=[]; owners={}
for p in [17,19,23,29,31]:
 ns=list(range((a+p-1)//p*p,b+1,p)); co=[n//p for n in ns]; D=lcm(*co)
 vals=[D//j for j in co]
 inds=[i for i in range(1<<len(ns)) if sum(v for k,v in enumerate(vals) if i>>k&1)%p==0 and all(n not in (a,b) or i>>k&1 for k,n in enumerate(ns))]
 g=len(groups); groups.append((p,ns,inds)); owners.update({n:g for n in ns})
core=[n for n in range(a,b+1) if n not in owners]
for n in core: owners[n]=len(groups); groups.append((0,[n],[1] if n in (a,b) else [0,1]))
offsets=[]; nvar=0; costs=[]
for p,ns,inds in groups:
 offsets.append(nvar); nvar+=len(inds)
 for i in inds: costs.append(sum(1/n for k,n in enumerate(ns) if i>>k&1))
A=lil_matrix((b-a,nvar)); B=lil_matrix((len(groups),nvar))
for g,((p,ns,inds),o) in enumerate(zip(groups,offsets)):
 for z,i in enumerate(inds):
  B[g,o+z]=1
  for k,n in enumerate(ns):
   if i>>k&1:
    if n>a: A[n-a-1,o+z]-=1
    if n<b: A[n-a,o+z]-=1
A=A.tocsr();B=B.tocsr()
for attempt in range(3000):
 required=set(random.sample([n for n in core if n==a or n==b or all(n%p for p in [13,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167])],random.randrange(10,35)))|{a,b}
 # independent row min + exact core geometry DP with row maybes
 forced=required.copy(); forbidden=set()
 for p,ns,inds in groups:
  for k,n in enumerate(ns):
   if all(i>>k&1 for i in inds):forced.add(n)
   if all(not(i>>k&1) for i in inds):forbidden.add(n)
 if any(n+1 in forbidden for n in forbidden):continue
 forced|={m for n in forbidden for m in (n-1,n+1) if a<=m<=b}
 x,y=1e5,1/a
 u,v=1e5,1/a
 for n in range(a+1,b+1):
  x,y=(1e5 if n in forced else y),(1e5 if n in forbidden else min(x,y)+1/n)
  u,v=(1e5 if n in forced else v),(1e5 if n in forbidden else min(u,v)+(1/n if n in core else 0))
 if y>1:continue
 rowmin=sum(min(costs[o:o+len(g[2])]) for g,o in zip(groups,offsets) if g[0])
 if v+rowmin>1:continue
 bounds=[(0,None)]*nvar
 for n in required:
  if n in core and len(groups[owners[n]][2])==2: bounds[offsets[owners[n]]]=(0,0)
 res=linprog(costs,A_ub=A,b_ub=-np.ones(b-a),A_eq=B,b_eq=np.ones(len(groups)),bounds=bounds,method='highs')
 if res.success and res.fun>1.000001:
  w=[max(0,round(-r*1000000)) for r in res.ineqlin.marginals]
  gs=[(p,ns,[i for i in inds if p or ns[0] not in required or i]) for p,ns,inds in groups]
  local=[]
  for p,ns,inds in gs:
   ls=[sum((F(1,n)*1000000-(w[n-a-1] if n>a else 0)-(w[n-a] if n<b else 0)) for k,n in enumerate(ns) if i>>k&1) for i in inds]
   local.append(min(ls))
  ex=(sum(w)+sum(local))/1000000
  if ex>1:
   print(a,b,float(ex),y,v+rowmin,sorted(required),flush=True)
   json.dump(dict(a=a,b=b,w=w,groups=gs,local=[str(x) for x in local],exact=str(ex),required=sorted(required)),open('contact_lp_branch_composite_hit.json','w'));quit()
 if attempt%100==0:print(attempt,flush=True)

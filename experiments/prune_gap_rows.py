from math import isqrt,lcm
from sympy import primerange
from collections import Counter
# exact propagation at large prime rows, with site status and forced gap neighbors.
# Uses nonempty subset support for zero residue. If row too long/large, leave unresolved.
for M in [1000,10000,100000,1000000]:
 a=M//3
 rows={};siteRow={};omit=set();keep=set();steps=0
 for p in primerange(isqrt(M)+1,M+1):
  ds=list(range((a+p-1)//p*p,M+1,p))
  if not ds:continue
  D=lcm(*(d//p for d in ds))
  W={d:D//(d//p) for d in ds}
  rows[p]=(ds,W)
  for d in ds:siteRow[d]=p
  if sum(W.values())<p:omit.update(ds)
 def propgap():
  for d in list(omit):
   if d>a:keep.add(d-1)
   if d<M:keep.add(d+1)
 def feas(p,ds,W,req,forbid):
  mask=(1<<p)-1;bits=1
  for d in ds:
   if d in forbid:continue
   r=W[d]%p
   R=((bits<<r)&mask)|(bits>>(p-r))
   bits=R if d in req else bits|R
  return bool(bits&1)
 # Record conflict sites but don't flood all other rows from an inconsistent core.
 propgap();conflict=len(keep&omit);forced=0;moreomit=0;rowconf=0
 for p,(ds,W) in rows.items():
  if p>100000 or len(ds)>50:continue
  req=set(ds)&(keep-omit);forbid=set(ds)&(omit-keep)
  if not req and not forbid:continue
  if not feas(p,ds,W,req,forbid):
   rowconf+=1;continue
  for d in ds:
   if d in req or d in forbid or d in omit&keep:continue
   if not feas(p,ds,W,req|{d},forbid):moreomit+=1
   if not feas(p,ds,W,req,forbid|{d}):forced+=1
 print(M,'initial omitted',len(omit),'forced-neighbor',len(keep),'overlap direct conflicts',conflict,'row conflicts',rowconf,'new omitted candidates',moreomit,'new retained candidates',forced,flush=True)

from difficult_scan import *
from itertools import product
def rowmenus(a,b,p):
 q=p
 while q*p<=b:q*=p
 while q>1:
  ds=[d for d in range((a+q-1)//q*q,b+1,q) if d%(q*p)]
  if ds:break
  q//=p
 if not ds or len(ds)>15:return None
 w=[pow(d//q,-1,p) for d in ds]
 return ds,[m for m in range(1<<len(ds)) if sum(w[i] for i in range(len(ds)) if m>>i&1)%p==0]
def prop(a,b,ps):
 F={};F[a]=F[b]=1
 rows=[v for p in ps if p<=b and (v:=rowmenus(a,b,p)) is not None]
 count=0
 while True:
  old=len(F)
  for ds,ms in rows:
   ms=[m for m in ms if all((m>>i&1)==F[d] for i,d in enumerate(ds) if d in F)]
   if not ms:return False,len(F),count
   for i,d in enumerate(ds):
    vals={m>>i&1 for m in ms}
    if len(vals)==1:F[d]=vals.pop()
  for d,x in list(F.items()):
   if x==0:
    for e in [d-1,d+1]:
     if a<=e<=b:
      if F.get(e,1)==0:return False,len(F),count
      F[e]=1
  count+=1
  if old==len(F):return True,len(F),count
if __name__=='__main__':
 ps=primes(600);hits=[]
 for a in range(10,170):
  for b in range(272*a//100,min(600,4*a),max(1,a//12)):
   F=forbidden(a,b,ps)
   if a in F or b in F or any(d+1 in F for d in F):continue
   ok,c,n=prop(a,b,ps)
   if ok:hits.append((a,b,c,n))
 print('surviving full top-layer row propagation',len(hits),hits[:20],flush=True)

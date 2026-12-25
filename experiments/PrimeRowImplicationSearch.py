from math import isqrt
from collections import defaultdict,deque
from itertools import combinations,product
def primes(n):
 p=[True]*(n+1);p[0]=p[1]=False
 for i in range(2,isqrt(n)+1):
  if p[i]:p[i*i:n+1:i]=[False]*((n-i*i)//i+1)
 return [i for i,v in enumerate(p) if v]
def rows(a,b,ps):
 for p in ps:
  if p>b:break
  q=p
  while q*p<=b:q*=p
  while q>1:
   ds=[d for d in range((a+q-1)//q*q,b+1,q) if d%(q*p)]
   if ds:break
   q//=p
  if not ds or len(ds)>14:continue
  w=[pow(d//q,-1,p) for d in ds]
  ms=[m for m in range(1<<len(ds)) if sum(w[i] for i in range(len(ds)) if m>>i&1)%p==0]
  yield p,q,ds,w,ms
def infer(a,b,rs):
 F={a:1,b:1}
 while True:
  old=len(F)
  for p,q,ds,w,ms in rs:
   ms=[m for m in ms if all((m>>i&1)==F[d] for i,d in enumerate(ds) if d in F)]
   if not ms:return None
   for i,d in enumerate(ds):
    v={m>>i&1 for m in ms}
    if len(v)==1:F[d]=v.pop()
  for d,x in list(F.items()):
   if not x:
    for e in [d-1,d+1]:
     if a<=e<=b:
      if F.get(e,1)==0:return None
      F[e]=1
  if old==len(F):return F
def graph(a,b,rs,F):
 E=defaultdict(dict)
 def edge(u,v,src):E[u][v]=src
 for d in range(a,b):
  edge((d,0),(d+1,1),('gap',d))
  edge((d+1,0),(d,1),('gap',d))
 for d,x in F.items():edge((d,1-x),(d,x),('fixed',d,x))
 for j,(p,q,ds,w,ms) in enumerate(rs):
  for i,k in combinations(range(len(ds)),2):
   have={((m>>i)&1,(m>>k)&1) for m in ms}
   for u,v in set(product([0,1],repeat=2))-have:
    edge((ds[i],u),(ds[k],1-v),('row',j))
    edge((ds[k],v),(ds[i],1-u),('row',j))
 return E
def path(E,s,t):
 Q=deque([s]);prev={s:None}
 while Q:
  u=Q.popleft()
  if u==t:
   L=[]
   while prev[u] is not None:L.append((prev[u],u,E[prev[u]][u]));u=prev[u]
   return L[::-1]
  for v in E[u]:
   if v not in prev:prev[v]=u;Q.append(v)
def check(a,b,ps):
 rs=list(rows(a,b,ps));F=infer(a,b,rs)
 if F is None:return None
 E=graph(a,b,rs,F)
 for i in range(a,b+1):
  if i in F:continue
  U=path(E,(i,0),(i,1));V=path(E,(i,1),(i,0))
  if U and V:return i,U,V,rs,F
 return False
if __name__=='__main__':
 ps=primes(5000);survive=0
 for a in range(10,1000,7):
  for ratio in (2.72,3.0,3.3,3.6,4,4.2,4.5):
   b=int(a*ratio)
   c=check(a,b,ps)
   if c is not None:
    survive+=1
    if c:
     i,U,V,rs,F=c
     print('HIT',a,b,i,'paths',U,V,'forced',len(F),flush=True)
     import json;json.dump(dict(a=a,b=b,i=i,U=U,V=V,rs=rs,F=F),open('s/implication_hit.json','w'));raise SystemExit
 print('unary survivors',survive,'no pair implication contradiction')

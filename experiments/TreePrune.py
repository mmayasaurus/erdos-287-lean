"""Exact factor DP on a forest of shared-prime gap clauses.
For each edge choose one selected endpoint; row factors optimize simultaneously
required cofactors. Remove non-tree edges to get a sound upper bound on cycles.
"""
from ComponentMassSearch import mult
from ConditionalRowPairSearch import getrow,forced
from sympy import primerange
from math import isqrt
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import sys
def check(a,b, keep=None):
 R={p:r for p in primerange(isqrt(b)+1,b+1) if(r:=getrow(p,a,b))}
 sites={p*j:(p,j) for p,(js,v) in R.items() for j in js}
 total=sum((r[1] for r in R.values()),F())+sum((F(1,d) for d in range(a,b+1) if d not in sites),F())
 if not 1<=total<=F(102,100):return None
 edges=[]
 for d,(p,j) in sites.items():
  if d+1 not in sites:continue
  q,k=sites[d+1];U,V=R[p][1],R[q][1];u=forced(p,R[p][0],j);v=forced(q,R[q][0],k)
  if u==U and v==V:continue
  vals=[x for x in [None if u is None else u+V,None if v is None else U+v] if x is not None]
  if not vals:return None
  edges.append((U+V-max(vals),p,j,q,k,d))
 # maximum-weight spanning forest, favor high loss then one-endpoint forcing
 parent={p:p for p in R}
 def root(p):
  while parent[p]!=p:p=parent[p]
  return p
 adj={p:[] for p in R};removed=[];chosen=[]
 for loss,p,j,q,k,d in sorted(edges,reverse=True):
  if keep is not None and d not in keep:continue
  u,v=root(p),root(q)
  if u==v:removed.append(d);continue
  chosen.append(d);parent[u]=v;adj[p].append((q,j,k,d));adj[q].append((p,k,j,d))
 seen=set();loss=F();largest=0;nodes=0
 def dfs(p,prev,req):
  children=[(q,j,k,d) for q,j,k,d in adj[p] if q!=prev]
  seen.add(p)
  tables=[(dfs(q,p,()),dfs(q,p,(k,))) for q,j,k,d in children]
  best=None
  for bits in product((0,1),repeat=len(children)):
   required=tuple(sorted(set(req)|{j for x,(q,j,k,d) in zip(bits,children) if x}))
   v=mult(p,R[p][0],required)
   if v is None:continue
   for x,t in zip(bits,tables):
    z=t[0] if x else t[1]
    if z is None:break
    v+=z
   else:best=v if best is None else max(best,v)
  return best
 dfs=lru_cache(None)(dfs)
 for p in R:
  if p in seen or not adj[p]:continue
  old=set(seen);best=dfs(p,None,());P=seen-old;largest=max(largest,len(P));nodes+=len(P)
  if best is None:return dict(a=a,b=b,kind='infeasible',nodes=len(P),removed=len(removed),chosen=chosen)
  loss+=sum(R[q][1] for q in P)-best
 if total-loss<1:return dict(a=a,b=b,base=float(total),bound=float(total-loss),largest=largest,nodes=nodes,removed=len(removed),chosen=chosen)
if __name__=='__main__':
 lo,hi,step=map(int,sys.argv[1:]);n=h=0
 for a in range(lo,hi,step):
  for b in range(round(2.7*a),round(3.2*a),max(1,a//90)):
   n+=1;r=check(a,b)
   if r:h+=1;print('HIT',r,flush=True)
  if n%10==0:print('progress',a,n,h,flush=True)
 print('total',n,h)

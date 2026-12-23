"""Combine pair losses on prime-disjoint adjacent edges.
Each loss is a rigorously computable upper bound reduction on disjoint rows.
Greedy matching is a lower bound for the maximum attainable loss."""
from ConditionalRowPairSearch import getrow,forced
from sympy import primerange
from math import isqrt
from fractions import Fraction as F
import sys
def check(a,b):
 rows={p:r for p in primerange(isqrt(b)+1,b+1) if(r:=getrow(p,a,b))}
 sites={p*j:(p,j) for p,(js,v) in rows.items() for j in js}
 total=sum((r[1] for r in rows.values()),F())+sum((F(1,d) for d in range(a,b+1) if d not in sites),F())
 if not 1<=total<=F(102,100):return None
 edges=[]
 for d,(p,j) in sites.items():
  if d+1 not in sites:continue
  q,k=sites[d+1]
  U,V=rows[p][1],rows[q][1];u=forced(p,rows[p][0],j);v=forced(q,rows[q][0],k)
  vals=[x for x in [None if u is None else u+V,None if v is None else U+v] if x is not None]
  if not vals:return None
  loss=U+V-max(vals)
  if loss>0:edges.append((loss,p,q,d))
 if not edges:return None
 edges.sort(reverse=True)
 if total-edges[0][0]<1:return None
 used=set();match=[]
 for loss,p,q,d in edges:
  if p not in used and q not in used:used.update([p,q]);match.append((loss,p,q,d))
 bound=total-sum((r[0] for r in match),F())
 if bound<1:return dict(a=a,b=b,rows=len(rows),mass=float(total),single=float(total-edges[0][0]),combined=float(bound),edges=[(p,q,d,str(loss)) for loss,p,q,d in match])
if __name__=='__main__':
 lo,hi,step=map(int,sys.argv[1:]);count=hits=0
 for a in range(lo,hi,step):
  for b in range(round(2.7*a),round(3.2*a),max(1,a//90)):
   count+=1
   r=check(a,b)
   if r:hits+=1;print('HIT',r,flush=True)
  if count%10==0:print('progress',a,count,hits,flush=True)
 print('total',count,hits,flush=True)

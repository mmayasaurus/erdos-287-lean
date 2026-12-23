"""Compare basic row bounds with cardinality-conditioned joint mass envelopes.
All LP results exploratory; exact certificate required for any exclusion."""
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
from sympy import primerange
from math import isqrt,lcm
import time
def row_table(p,js):
 D=lcm(*js);T={(0,0):(0,0)}
 for j in js:
  w=D//j;B=T.copy()
  for (r,s),(l,u) in T.items():
   k=((r+w)%p,s+1);a,b=B.get(k,(l+w,u+w));B[k]=(min(a,l+w),max(b,u+w))
  T=B
 return D,{s:(l,u) for (r,s),(l,u) in T.items() if r==0}
def solve(a,b,mode):
 n=b-a+1;rows=[];size=n
 for p in primerange(isqrt(b)+1,b+1):
  js=list(range((a+p-1)//p,b//p+1))
  if not js:continue
  D,T=row_table(p,js);
  if len(T)<2:continue
  rows.append((p,js,D,T,size));size+=len(T) if mode else 0
 cons=[];eq=[]
 for i in range(n-1):cons.append(({i:-1,i+1:-1},-1))
 for p,js,D,T,start in rows:
  inds=[j*p-a for j in js];w={i:1/(i+a) for i in inds}
  if not mode:
   cons.append(({i:1 for i in inds},max(T)))
   cons.append(({i:-1 for i in inds},-min(T)))
   cons.append((w,max(u for l,u in T.values())/(D*p)))
   cons.append(({i:-v for i,v in w.items()},-min(l for l,u in T.values())/(D*p)))
  else:
   sidx={s:start+j for j,s in enumerate(T)}
   eq.append(({idx:1 for idx in sidx.values()},1))
   eq.append(({**{i:1 for i in inds},**{idx:-s for s,idx in sidx.items()}},0))
   cons.append(({**w,**{sidx[s]:-u/(D*p) for s,(l,u) in T.items()}},0))
   cons.append(({**{i:-v for i,v in w.items()},**{sidx[s]:l/(D*p) for s,(l,u) in T.items()}},0))
 def sparse(cs):
  A=lil_matrix((len(cs),size));B=np.array([rhs for _,rhs in cs])
  for j,(r,_) in enumerate(cs):
   for i,x in r.items():A[j,i]=x
  return A.tocsr(),B
 A,B=sparse(cons);E,F=sparse(eq)
 c=np.array([-1/(i+a) if i<n else 0 for i in range(size)])
 bounds=[(1,1) if i in (0,n-1) else (0,1) for i in range(size)]
 opt=linprog(c,A_ub=A,b_ub=B,A_eq=E if eq else None,b_eq=F if eq else None,bounds=bounds,method='highs')
 return -opt.fun if opt.success else -1
if __name__=='__main__':
 hits=[];improved=0;tested=0
 for a in range(25,181,2):
  for b in range(round(2.7*a),round(3.2*a),max(1,a//20)):
   old=solve(a,b,0)
   if old<1-1e-8:continue
   new=solve(a,b,1);tested+=1
   if new<old-1e-7:improved+=1
   if new<1-1e-8:
    hits.append((a,b,old,new));print('HIT',hits[-1],flush=True)
  if a%10==0:print('progress',a,tested,improved,len(hits),flush=True)
 print('total',tested,improved,hits)

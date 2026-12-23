"""Replace explicit subset pattern enumeration by exact residue maximum DP.
For each adjacent pair, the two branches' maximum masses are exact."""
from ConditionalRowDP import cond
from sympy import primerange
from math import isqrt
from fractions import Fraction as F
from functools import lru_cache
@lru_cache(maxsize=20000)
def getrow(p,a,b):
 js=tuple(range((a+p-1)//p,b//p+1))
 d,m=cond(p,js)
 if m<=0:return None
 return js,F(m,d*p)
@lru_cache(maxsize=100000)
def forced(p,js,c):
 d,m=cond(p,js,[c]);return F(m,d*p) if m>=0 else None
def check(a,b):
 rows={p:r for p in primerange(isqrt(b)+1,b+1) if(r:=getrow(p,a,b))}
 if not rows:return None
 total=sum((r[1] for r in rows.values()),F())+sum((F(1,d) for d in range(a,b+1) if not any(d%p==0 for p in rows)),F())
 if not 1<=total<=F(102,100):return None
 sites={p*j:(p,j) for p,(js,v) in rows.items() for j in js}
 best=F();edge=None
 for d,(p,j) in sites.items():
  if d+1 not in sites:continue
  q,k=sites[d+1]
  if p==q:continue
  U,V=rows[p][1],rows[q][1];u=forced(p,rows[p][0],j);v=forced(q,rows[q][0],k)
  candidates=[x for x in [None if u is None else u+V,None if v is None else U+v] if x is not None]
  if not candidates:return (a,b,p,q,d,'infeasible')
  loss=U+V-max(candidates)
  if loss>best:best=loss;edge=(p,q,d)
 if total-best<1:return (a,b,edge,float(total),float(total-best))
if __name__=='__main__':
 for a in (64,66,86,92,115):
  b={64:184,66:187,86:250,92:264,115:331}[a];print('known',check(a,b),flush=True)
 hits=[];n=0
 for a in range(10000,30001,2000):
  for b in range(round(2.7*a),round(3.2*a),max(1,a//10)):
   n+=1;r=check(a,b)
   if r:hits.append(r);print('HIT',r,flush=True)
  if a%30==1:print('progress',a,n,len(hits),flush=True)
 print('total',n,len(hits))

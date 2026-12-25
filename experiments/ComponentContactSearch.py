from fractions import Fraction
from math import isqrt
from itertools import combinations
def primes(b):
 return [p for p in range(2,b+1) if all(p%d for d in range(2,isqrt(p)+1))]
def make(a,b,p):
 ds=list(range((a+p-1)//p*p,b+1,p))
 if len(ds)>14:return None
 ms=[]
 for mask in range(1<<len(ds)):
  s=sum((Fraction(1,d) for i,d in enumerate(ds) if mask>>i&1),Fraction())
  if s.denominator%p!=0:ms.append((s,mask))
 return ds,ms
def compare(a,b):
 rows={p:v for p in primes(b) if p*p>b and (v:=make(a,b,p)) is not None}
 out=[]
 for p,q in combinations(rows,2):
  A,X=rows[p];B,Y=rows[q]
  edges=[(i,j) for i,d in enumerate(A) for j,e in enumerate(B) if abs(d-e)==1]
  if not edges:continue
  ind={u+v for u,m in X for v,n in Y}
  joint={u+v for u,m in X for v,n in Y if all((m>>i&1) or(n>>j&1) for i,j in edges)}
  if joint:
   holes=sorted(x for x in ind-joint if min(joint)<x<max(joint))
   if holes:out.append((p,q,len(X),len(Y),len(edges),len(holes),str(holes[-1])))
 return out
if __name__=='__main__':
 for a,b in [(10,70),(30,84),(100,280),(200,560),(300,840),(500,1400)]:
  v=compare(a,b);print(a,b,len(v),sorted(v,key=lambda x:x[-2],reverse=True)[:3],flush=True)

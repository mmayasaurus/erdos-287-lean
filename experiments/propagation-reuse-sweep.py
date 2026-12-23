# A certificate of finite reference cofactor rows can persist across
# endpoint intervals, provided all relevant multiples stay in the row.
from math import lcm
from fractions import Fraction
from sympy import primerange
# Search triple certificates across intervals with primes p where some rows
# are nontrivial. Ignore all higher primes in this experiment.
# Only count structurally stronger propagation after initial omitted bits.
for U in range(90,601,5):
 hits=[];tested=0
 for A in range((U+6)//7,(U+2)//3,max(1,U//50)):
  rows=[]
  for p in primerange(2,min(U//5,70)+1):
   q=p
   while q*p<=U:q*=p
   s=list(range(((A+q-1)//q)*q,U+1,q))
   if not s or len(s)>12:continue
   ws=[pow(d//q,-1,p) for d in s]
   ms=[m for m in range(1<<len(s)) if sum(w for i,w in enumerate(ws) if m>>i&1)%p==0]
   z=0
   for m in ms:z|=m
   rows.append((p,q,s,ms,[d for i,d in enumerate(s) if not(z>>i&1)]))
  # skip cases direct forced-row adjacent gap already excludes
  omit=set(d for r in rows for d in r[4])
  if any(d+1 in omit for d in omit):continue
  tested+=1
  for p,q,s,ms,om in rows:
   forced={i for i,d in enumerate(s) if d-1 in omit or d+1 in omit}
   if not forced:continue
   if not any(all(m>>i&1 for i in forced) for m in ms):
    used={p}
    for i in forced:
     d=s[i]
     for pp,qq,ss,mm,oo in rows:
      if d-1 in oo or d+1 in oo:used.add(pp)
    hits.append((A,U,p,sorted(forced),sorted(used)));break
 if tested or hits: print(U,'baseline survivors',tested,'new',len(hits),'first',hits[:2],flush=True)

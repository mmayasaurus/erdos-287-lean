from fractions import Fraction
from itertools import product
from math import lcm
from sympy import primerange
# Impose row congruence on bounded-cofactor rows. Check if pairwise
# disjoint rows can still be coupled by adjacent omissions.
for M in (100,300,1000,3000):
 A=(M+2)//3
 rows=[]
 for p in primerange(2,M+1):
  if p*p<=M:continue
  sites=list(range(((A+p-1)//p)*p,M+1,p))
  if not 2<=len(sites)<=15:continue
  c=[x//p for x in sites]
  weights=[pow(d,-1,p) for d in c]
  allowed=[mask for mask in range(1<<len(sites)) if sum(w for i,w in enumerate(weights) if mask>>i&1)%p==0]
  if len(allowed)>1:rows.append((p,sites,allowed))
 total=0;bad=0;coupled=0
 for i,(_,a,ms) in enumerate(rows):
  for _,b,ns in rows[:i]:
   edges=[(i,j) for i,x in enumerate(a) for j,y in enumerate(b) if abs(x-y)==1]
   if not edges:continue
   total+=1
   ok=sum(all((m>>u&1) or (n>>v&1) for u,v in edges) for m in ms for n in ns)
   if ok==0:bad+=1
   if ok<len(ms)*len(ns):coupled+=1
 print(M,len(rows),'coupled pairs',total,'restricted',coupled,'incompatible',bad,flush=True)
 # Triple compatibility on connected triples of rows (bounded size).
 from itertools import combinations,product
 adj={}
 for i,j in combinations(range(len(rows)),2):
  e=[(u,v) for u,a in enumerate(rows[i][1]) for v,b in enumerate(rows[j][1]) if abs(a-b)==1]
  if e:adj[i,j]=e
 tested=0;bad=0
 for i,j,k in combinations(range(len(rows)),3):
  if sum((a,b) in adj for a,b in ((i,j),(i,k),(j,k)))<2:continue
  if max(len(rows[i][1]),len(rows[j][1]),len(rows[k][1]))>12:continue
  tested+=1
  def ok(i,j,m,n):return all((m>>u&1) or (n>>v&1) for u,v in adj.get((i,j),[]))
  if not any(ok(i,j,m,n) and ok(i,k,m,o) and ok(j,k,n,o) for m,n,o in product(rows[i][2],rows[j][2],rows[k][2])):bad+=1
 print('connected triples',tested,'incompatible',bad,flush=True)

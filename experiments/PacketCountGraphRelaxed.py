"""Necessary residual congruence with gap clauses between two-pattern rows.
Connected packet components are enumerated exactly (small), compressing
identical rational mass to a multiplicity. All other sites independent:
the test is a relaxation of the actual subset, never a sufficiency claim."""
from PacketConflictExperiment import patterns
from sympy import primerange
from math import lcm,isqrt
from fractions import Fraction as F
from collections import Counter,defaultdict
import sys
def check(a,b):
 rows={};zero=set();packet={};empty=set()
 for p in primerange(isqrt(b)+1,b+1):
  lo=(a+p-1)//p;hi=b//p
  if lo>hi:continue
  P=patterns(p,lo,hi)
  if P is None:
   if hi-lo<15:
    A=lcm(*range(lo,hi+1));v=[0]
    for j in range(lo,hi+1):v+=[x+A//j for x in v]
    if all(x%p for x in v[1:]):empty.update(p*j for j in range(lo,hi+1))
   continue
  rows[p]=sum((F(1,p*j) for j in P),F())
  for j in range(lo,hi+1):
   if j in P:packet[p*j]=p
   else:zero.add(p*j)
 # omit empty rows in this comparison
 # no endpoint requirement in comparison # endpoints required
 if any(d+1 in zero for d in zero):return 'zero'
 forced={packet[x] for d in zero for x in (d-1,d+1) if x in packet}
 free=[d for d in range(a,b+1) if d not in zero and d not in packet]
 ffree={x for d in zero for x in (d-1,d+1) if x in free}
 edges=set()
 for d,p in packet.items():
  if d+1 in packet:
   q=packet[d+1]
   if p==q:forced.add(p)
   else:edges.add(tuple(sorted((p,q))))
 edges={e for e in edges if not forced.intersection(e)}
 if not edges:return 'noedge'
 # Group graph by equal exact mass, giving count vectors. For each component
 # enumerate only vertex covers, retain all possible mass totals.
 graph=defaultdict(set)
 for p,q in edges:graph[p].add(q);graph[q].add(p)
 unseen=set(graph);choices=[];incomp=set();nontrivial=0;counts=[]
 while unseen:
  stack=[unseen.pop()];comp=set(stack)
  while stack:
   p=stack.pop()
   for q in graph[p]&unseen:
    unseen.remove(q);comp.add(q);stack.append(q)
  if len(comp)>20:continue
  C=sorted(comp);ix={q:i for i,q in enumerate(C)}
  E=[(1<<ix[p])|(1<<ix[q]) for p,q in edges if p in comp]
  w=[rows[p] for p in C];groups=sorted(set(w));gi=[groups.index(x) for x in w]
  vectors=set()
  for m in range(1<<len(C)):
   if not all(m&e for e in E):continue
   v=[0]*len(groups)
   for i,j in enumerate(gi):
    if m>>i&1:v[j]+=1
   vectors.add(tuple(v))
  vals={sum((n*r for n,r in zip(v,groups)),F()) for v in vectors}
  choices.append(vals);incomp|=comp;nontrivial+=1;counts.append((len(C),len(groups),len(vectors)))
 if not choices:return 'big'
 D=lcm(*(list(free)+[r.denominator for r in rows.values()]))
 T=D-sum(D//d for d in ffree)-sum(int(D*rows[p]) for p in forced)
 W=[D//d for d in free if d not in ffree]+[int(D*r) for p,r in rows.items() if p not in forced]
 V=[D//d for d in free if d not in ffree]+[int(D*r) for p,r in rows.items() if p not in forced|incomp]
 C=[{int(D*x) for x in v} for v in choices]
 def reach(q,weights,groups=()):
  mask=(1<<q)-1;state=1
  for vals in groups:
   nxt=0
   for w in {x%q for x in vals}:
    nxt|=((state<<w)|(state>>(q-w)))&mask
   state=nxt
  for w in weights:
   s=w%q
   if s:state|=((state<<s)|(state>>(q-s)))&mask
   if state==mask:break
  return bool(state>>(T%q)&1)
 for p in primerange(2,100):
  q=p
  while D%q==0 and q<=250000:
   if not reach(q,V,C):
    if reach(q,W):return ('new',a,b,q,counts)
    return 'old'
   q*=p
 return ('pass',counts)
if __name__=='__main__':
 lo,hi,step=map(int,sys.argv[1:]);stats=Counter();biggest=0;compress=0
 for a in range(lo,hi,step):
  for b in range(round(2.7*a),round(3.1*a),max(1,a//50)):
   r=check(a,b);key=r if isinstance(r,str) else r[0];stats[key]+=1
   if key=='new':print('NEW',r,flush=True)
   if key=='pass':
    for v,g,k in r[1]:biggest=max(biggest,v);compress+=v-g
  if a%10==0:print(a,stats,'largest component',biggest,'duplicate masses',compress,flush=True)
 print(stats,'largest component',biggest,'duplicate masses',compress)

from fractions import Fraction
from math import lcm,gcd
from itertools import combinations

from sympy import factorint
def hsum(xs):return sum((Fraction(1,d) for d in xs),Fraction(0))
def support(a,M):
 S=set(range(a,M+1));K={a,M}
 while True:
  bad=set()
  for p,e in factorint(lcm(*S)).items():
   row=[d for d in S if d%(p**e)==0]
   if len(row)==1:bad.add(row[0])
  if bad&K:return None
  S-=bad
  if not K<=S:return None
  for i in range(a,M):
   if i not in S and i+1 not in S:return None
   if i not in S:K.add(i+1)
   if i+1 not in S:K.add(i)
  if not bad:return sorted(S),K
def can_graph(S):
 G={d:set() for d in S}
 for x,y in combinations(S,2):
  if gcd(x,y)>1:G[x].add(y);G[y].add(x)
 return G
def comps(G,T=()):
 left=set(G)-set(T);C=[]
 while left:
  d=left.pop();seen={d};todo=[d]
  while todo:
   d=todo.pop()
   for x in G[d]&left:
    seen.add(x);todo.append(x)
   left-=seen
  C.append(seen)
 return C
def useful(T,G):
 C=comps(G,T)
 if len(C)<2:return None
 return C,lcm(*T)
n=art=artforced=excluded=0;examples=[]
for M in range(30,201):
 for a in range(max(2,M//8),M//2):
  z=support(a,M)
  if not z:continue
  S,K=z
  if hsum(S)<1 or hsum(K)>1:continue
  n+=1
  G=can_graph(S)
  if len(comps(G))!=1:continue
  for d in G:
   v=useful([d],G)
   if not v:continue
   art+=1
   if d not in K:continue
   artforced+=1
   C,L=v
   forced=[x for x in C if x & K]
   if len(forced)<2:continue
   from itertools import combinations
   # If components on both sides contain selected forced sites, their
   # gcd allocations must collectively cover d; all mass is on those.
   for c in forced:
    gc=gcd(lcm(*c),L)
    if gc*hsum(c)<1:
     excluded+=1
     if len(examples)<5:examples.append((a,M,d,sorted(c),gc))
print(n,art,artforced,excluded,examples)

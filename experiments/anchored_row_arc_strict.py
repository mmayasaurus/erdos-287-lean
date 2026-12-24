from fractions import Fraction as F
from itertools import combinations
import random
from sympy import factorint,primerange
rng=random.Random(287)
found=0; tested=0
for t in range(200000):
 M=rng.randrange(22,180)
 a=rng.randrange(max(2,M//7),max(3,M//2));b=rng.randrange(a+1,M)
 A=[a]
 while A[-1]<b:A.append(min(b,A[-1]+rng.randrange(1,3)))
 S=sum((F(1,d) for d in A),F())
 if S>=1:continue
 Q=[p**e for p,e in factorint(S.denominator).items()]
 if any(not any(d%q==0 for d in range(b+1,M+1)) for q in Q):continue
 Q=sorted(set(Q)|{max(p**e for e in range(1,1+M.bit_length()) if p**e<=M) for p in primerange(2,M+1)})
 rows={}
 for q in Q:
  D=[d for d in range(b+1,M+1) if d%q==0]
  if not D or len(D)>8:continue
  P=[]
  for mask in range(1<<len(D)):
   P1={d for k,d in enumerate(D) if mask>>k&1}
   r=S+sum((F(1,d) for d in P1),F())
   if r.denominator%q:P.append(P1)
  if not P:break
  rows[q]=(set(D),P)
 else:
  tested+=1
  # current row patterns include all constraints. Check gap across union of two rows.
  for (q,(D,P)),(r,(E,T)) in combinations(rows.items(),2):
   I=D&E
   edges=[(n,n+1) for n in D|E if n+1 in D|E]
   if not I and not edges:continue
   if len(P)<2 or len(T)<2:continue
   def ok(x,y):
    if (x&I)!=(y&I):return False
    return all(n in x|y or m in x|y for n,m in edges)
   pairs=[(x,y) for x in P for y in T if (x&I)==(y&I)]
   if not pairs or not all(any(n in x|y or m in x|y for x,y in pairs) for n,m in edges):continue
   if not any(ok(x,y) for x,y in pairs):
    print(A,M,S,q,sorted(D),P,r,sorted(E),T,'edges',edges,flush=True)
    found+=1
    if found>=3:break
  if found>=3:break
print('found',found,'tested',tested,'trials',t+1)

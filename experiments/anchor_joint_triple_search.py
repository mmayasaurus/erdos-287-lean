from math import lcm, gcd
from fractions import Fraction as F
from itertools import combinations
from random import Random
from sympy import factorint, primerange
# independent exact DP over selected denominators, retaining row residues
def joint(A,M,qs):
 b=A[-1];D=lcm(*A,*range(b+1,M+1));W=[D//d for d in range(b+1,M+1)]
 S=sum(D//d for d in A)
 mod=lcm(*(p**(max(0,factorint(D,limit=1000).get(p,0)+1-e)) for p,e in qs))
 if mod>100000:return None
 prev1={S%mod};prev0=set()
 for d,w in zip(range(b+1,M+1),W):
  nxt1={(x+w)%mod for x in prev0|prev1}
  prev0,prev1=prev1,nxt1
  if len(prev0)==len(prev1)==mod:return True
 return 0 in prev0|prev1
rng=Random(287)
found=0;tested=0
for t in range(10000):
 M=rng.randrange(16,65);a=rng.randrange(max(2,M//6),max(3,M//2));b=rng.randrange(a+1,M)
 A=[a]
 while A[-1]<b:A.append(min(b,A[-1]+rng.randrange(1,3)))
 if sum((F(1,d) for d in A),F())>=1:continue
 Q=[(int(p),max(e for e in range(1,M.bit_length()+1) if p**e<=M)) for p in primerange(2,M+1)]
 Q=[(p,e) for p,e in Q if sum(d%(p**e)==0 for d in range(b+1,M+1))>=2]
 # only highest level, thus modulus p for each
 for q,r,u in combinations(Q,3):
  if not all(joint(A,M,v) for v in ([q,r],[q,u],[r,u])):continue
  tested+=1
  if joint(A,M,[q,r,u]) is False:
   print('A',A,'M',M,'levels',q,r,u,flush=True)
   found+=1
   if found>=3:break
 if found>=3:break
print('trials',t+1,'tested',tested)

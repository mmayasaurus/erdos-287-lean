from itertools import combinations,product
from collections import defaultdict
from sympy import primerange
from math import isqrt
import json
P=list(primerange(5,20000))
Psq={p:p*p for p in P}
D=defaultdict(list)
for i,p in enumerate(P):
 for q in P[i+1:]:
  if q*q>2*(p*p-1):break
  D[p*p+q*q].append((p,q))
cnt=0
for pairs in D.values():
 for (p,r),(q,s) in combinations(pairs,2):
  if len({p,q,r,s})<4:continue
  p0=min(p,q,r,s);M=p0*p0-1
  if max(p,q,r,s)**2>2*M:continue
  for seq in [(p,q,r,s),(p,s,r,q)]:
   cnt+=1
   P4=p*q*r*s
   crt=[(P4//t)*pow(P4//t,-1,t) for t in seq]
   for eps in product((-1,1),repeat=4):
    if eps[0]-eps[1]+eps[2]-eps[3]:continue
    # x_i=(-1)^i*x0+b_i.
    bs=[0]
    for i in range(3):bs.append(seq[i]**2-bs[-1]+eps[i])
    residues=[(-1)**(i+1)*bs[i]%seq[i] for i in range(4)]
    x=sum(a*b for a,b in zip(residues,crt))%P4
    if x<1 or x>M:continue
    xs=[(-1)**i*x+bs[i] for i in range(4)]
    ys=[t*t-z for t,z in zip(seq,xs)]
    nums=xs+ys
    if len(set(nums))==8 and all(1<=z<=M for z in nums):
     print('HIT',seq,eps,xs,ys,M);quit()
print('no valid, oriented identities',cnt,'prime limit',P[-1])

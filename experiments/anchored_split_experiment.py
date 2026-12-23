# Test deterministic anchored coverage by two residue blocks, including
# cases where the total cofactor set is not saturated.
from sympy import primerange
def bit(p,cs):
 m=(1<<p)-1;b=1
 for c in cs:
  w=pow(c,-1,p)
  b|=((b<<w)|(b>>(p-w)))&m
 return b
for P in (100,500,2000):
 rows=total=full=split=0
 for p in primerange(P,2*P):
  for H in range(8, min(p-1,75),2):
   C=list(range((H+1)//2,H+1))
   if len(C)<4:continue
   # deterministic odd/even split uses actual two disjoint blocks
   a,b=bit(p,C[::2]),bit(p,C[1::2]); f=bit(p,C); total+=1
   full+=f.bit_count()==p; split+=a.bit_count()+b.bit_count()>p
 print(P,total,full,split)

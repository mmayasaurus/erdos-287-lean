"""Exact arithmetic for two-layer coupling on shifted 13-site intervals.
Normalize p^a/d modulo p^r by removing all p factors of d.
The normalized constraints are necessary for sum-one when a>=r."""
from itertools import product
def row(t,p,a,r):
 mod=p**r
 out=[]
 for d in range(t+7,t+20):
  v=0;x=d
  while x%p==0:x//=p;v+=1
  assert v<=a
  out.append((p**(a-v)*pow(x,-1,mod))%mod)
 return out
for t in (0,5184,10*5184,1000*5184):
 w2=row(t,2,4,2);w3=row(t,3,2,2)
 assert w2==[0,2,0,0,0,0,0,0,0,1,0,0,0]
 assert w3==[0,0,1,0,0,3,0,0,6,0,0,5,0]
 allgap=ind2=ind3=joint=0
 for bits in product(range(2),repeat=11):
  x=(1,)+bits+(1,)
  if any(x[i]+x[i+1]==0 for i in range(12)):continue
  allgap+=1
  a=sum(i*j for i,j in zip(x,w2));b=sum(i*j for i,j in zip(x,w3))
  ind2+=a%4==0 and b%3==0
  ind3+=a%2==0 and b%9==0
  joint+=a%4==0 and b%9==0
 assert ind2 and ind3 and joint==0
 print('translation',t,'gap-valid',allgap,'2-digit 2 and 1-digit 3',ind2,'1-digit 2 and 2-digit 3',ind3,'joint',joint)

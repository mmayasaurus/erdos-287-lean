"""Construct actual gap-valid same-cardinality reciprocal sums near 1.
Use exact integer lower/upper rounding at Q=10^70. At each stage
reserve enough disjoint Prouhet cells to refine the previous crossing.
This is approximate equality only, not an Erdos 287 counterexample."""
from decimal import Decimal,getcontext
from math import exp,log,gcd
from fractions import Fraction
from hashlib import sha256
getcontext().prec=65
Q=10**70

def run(M,alpha=.30,R=3,s2=40,s3=140,delta=.07):
 m=int(M*alpha)
 # reserve R-2 disjoint blocks, use fixed order tunings
 blocks=[]; right=M-1
 for r in range(R-1,1,-1):
  left=right-int(delta*M)+1
  # large fixed span to provide enough refinement budget
  s=s2 if r==2 else s3 if r==3 else 3000
  step=s*(2**r-1)+6
  cells=[]
  start=left+1
  while gcd(start,6)!=1:start+=1
  for n in range(start,right-step+1,step):
   even=[n+s*j for j in range(2**r) if j.bit_count()%2==0]
   odd=[n+s*j for j in range(2**r) if j.bit_count()%2==1]
   w=lambda a:sum(Q//d for d in a)
   gain=w(even)-w(odd)
   if gain<=0: return
   cells.append((even,odd,gain))
  blocks.append((r,cells))
  right=left-2
 blocks.sort()
 reserve={i for _,cells in blocks for _,odd,_ in cells for i in odd}
 # choose fixed free holes count based on both packed endpoints, and reservation mass
 full=sum(Q//n for n in range(m,M+1));target=full-Q
 base=sum(Q//i for i in reserve);lo=m+1;hi=right-1
 L=[];Rr=[];lweight=rweight=0
 for j in range((hi-lo)//2+1):
  x=lo+2*j;y=hi-2*j
  if x>hi:break
  L.append(x);Rr.append(y);lweight+=Q//x;rweight+=Q//y
  if base+lweight>=target and base+rweight<=target:break
 # mid-bracket choose stronger interior count than earliest hit
 h=len(L);extra=int(.012*M)
 if h+extra <= (hi-lo)//2+1:
  LL=[lo+2*j for j in range(h+extra)];RR=[hi-2*j for j in range(h+extra)]
  if base+sum(Q//d for d in RR)<target: L,Rr=LL,RR
 h=len(L)
 assert base+sum(Q//i for i in L)>=target>=base+sum(Q//i for i in Rr)
 # use right-packed state then move holes left, exactly monotone
 holes=sorted(Rr);mass=base+sum(Q//i for i in holes);cross=False
 for j in range(h):
  targetpos=lo+2*j
  # binary-search first safe leftward position retaining mass<=target
  old=holes[j]
  if old==targetpos:continue
  gain=Q//targetpos-Q//old
  if mass+gain<=target:
   holes[j]=targetpos;mass+=gain;continue
  l,r=targetpos,old
  while l<r:
   mid=(l+r)//2
   if mass+Q//mid-Q//old<=target:r=mid
   else:l=mid+1
  holes[j]=l;mass+=Q//l-Q//old
  cross=True;break
 assert cross and mass<=target
 errors=[('coarse',Decimal(target-mass)/Q)]
 for r,cells in blocks:
  assert sum(g for _,_,g in cells)>target-mass,(M,r,target-mass,sum(g for _,_,g in cells))
  for even,odd,g in cells:
   if mass+g>target:break
   reserve.difference_update(odd);reserve.update(even);mass+=g
  errors.append((r,Decimal(target-mass)/Q))
  crossing=(even,odd,g)
 F=set(holes)|reserve
 assert len(F)==h+sum(len(odd) for _,cells in blocks for _,odd,_ in cells)
 assert m not in F and M not in F and not any(i+1 in F for i in F)
 # selected sum is full minus omitted, exact floor sum of retained terms
 T=sum(Q//n for n in range(m,M+1) if n not in F)
 assert T==full-mass
 gap=Decimal(T-Q)/Q;bound=gap+Decimal(M-m+1-len(F))/Q
 even,odd,g=crossing
 G=(F-set(odd))|set(even)
 assert len(G)==len(F) and m not in G and M not in G and not any(i+1 in G for i in G)
 below=gap-Decimal(g)/Q;below_upper=below+Decimal(M-m+1-len(G))/Q
 assert below_upper<0 and gap>0
 delta=sum((Fraction(1,d) for d in even),Fraction())-sum((Fraction(1,d) for d in odd),Fraction())
 assert gcd(delta.denominator,6)==1 and delta.numerator%(6**r)==0
 print('neutral flip',r,'modulus',6**r,'denominator digits',len(str(delta.denominator)),flush=True)
 print('M',M,'R',R,'s2',s2,'s3',s3,'holes',len(F),'errors',errors,'above',gap,'below upper',below_upper,'hash above',sha256(','.join(map(str,sorted(F))).encode()).hexdigest(),'hash below',sha256(','.join(map(str,sorted(G))).encode()).hexdigest(),flush=True)
for M in (100000,1000000):
 for s2,s3 in ((12,30),(24,84),(42,144),(84,222)):
  try:run(M,.30,4,s2,s3,delta=.07);break
  except AssertionError:pass
 else:print(M,'no bounded witness',flush=True)

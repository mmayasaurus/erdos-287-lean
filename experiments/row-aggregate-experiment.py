from fractions import Fraction as Q
from math import lcm
from random import Random
from sympy import primerange
rng=Random(287)
# Prime recurrence validates support but not depth. Quantify genuine
# additional rejection at p^e when multiple sites survive.
for M in (100,1000,10000):
 unique=0;recur=0;recur_fail=0;rows=0
 powers=[]
 for p in primerange(2,M+1):
  q=p
  while q<=M:powers.append((p,q));q*=p
 for _ in range(30):
  a=[M//3]
  while a[-1]<M:a.append(a[-1]+rng.randrange(1,3))
  a=set(a)
  for p,q in powers:
   b=[x for x in range(((min(a)+q-1)//q)*q,max(a)+1,q) if x in a]
   if not b:continue
   rows+=1
   if len(b)==1:unique+=1
   else:
    recur+=1
    # q multiplied by row sum must have denominator not divisible by p
    # before q factor removed, equivalent to q ∤ original reduced den.
    v=sum((Q(1,d) for d in b),Q())
    recur_fail+=v.denominator%q==0
 print(M,'nonempty',rows,'unique',unique,'multi',recur,'multi fail reduced',recur_fail,flush=True)
# The implication is a reformulation of the original valuation constraint,
# not novel. Compare only to recurrence to quantify the limitation.

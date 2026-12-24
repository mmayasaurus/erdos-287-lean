from fractions import Fraction as F
import random, math
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from sympy import factorint
rng=random.Random(287)
npass=0
for t in range(18000):
    M=rng.randrange(12,110)
    a=rng.randrange(max(2,M//5),max(3,M//2))
    b=rng.randrange(a+1,M)
    A=[a]
    while A[-1]<b:
        A.append(min(b,A[-1]+rng.randrange(1,3)))
    residual=1-sum((F(1,d) for d in A),F())
    if residual<=0:continue
    D=list(range(b+1,M+1))
    Q=[p**e for p,e in factorint(residual.denominator).items()]
    C=[{d for d in D if d%q==0} for q in Q]
    if any(not v for v in C):continue
    R=[2*q for q in Q]
    for n in range(b+1,M):
        R.append(2*n+1)
        C.append({n,n+1})
    if not R:continue
    mat=np.array([[int(d in c) for c in C] for d in D])
    cap=np.array([1/d for d in D])
    lp=linprog(-np.ones(len(R)),A_ub=mat,b_ub=cap,bounds=(0,None),method='highs')
    if not lp.success:continue
    if -lp.fun<=float(residual)+1e-8:continue
    # maximal disjoint requirement bound: each constraint priced at its cheapest site.
    costs=np.array([1/max(c) for c in C])
    if any(cost>float(residual) for cost in costs):continue
    ilp=milp(-costs,integrality=np.ones(len(R)),bounds=Bounds(0,1),constraints=LinearConstraint(mat,0,1))
    if not ilp.success or -ilp.fun>float(residual)-1e-8:continue
    scale=10**8
    w=[F(int(max(0,x)*scale-1e-6),scale) for x in lp.x]
    assert all(sum(w[i] for i,c in enumerate(C) if d in c)<=F(1,d) for d in D)
    if sum(w)<=residual:continue
    print('A',A,'M',M,'residual',residual,'lp',float(sum(w)),'disjoint',-ilp.fun,'weights',[(r,str(x)) for r,x in zip(R,w) if x],flush=True)
    npass+=1
    if npass>=4:break
print('found',npass,'trials',t+1)

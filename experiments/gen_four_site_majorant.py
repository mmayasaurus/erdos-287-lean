# Four consecutive cofactor multipliers 1,2,3,4 (weights 12,6,4,3),
# and 3,4,5,6 (weights 20,15,12,10) with distinct values.
import numpy as np
from scipy.optimize import linprog
from itertools import combinations
for weights in ([12,6,4,3],[20,15,12,10],[6,4,3,2]):
 values=sorted(set(sum(c) for k in range(len(weights)+1) for c in combinations(weights,k)))
 W=sum(weights);S=sorted(set(abs(2*x-W) for x in values));D=sorted(set(abs(a-b) for a in values for b in values)-{0})
 x=np.linspace(0,np.pi,20001);f=np.cos(np.outer(x,S));g=np.cos(2*np.outer(x,D))-1
 A=np.r_[np.c_[f,-g],np.c_[-f,-g],[[0]*len(S)+[1]*len(D)]]
 rhs=np.r_[np.ones(2*len(x)),1];c=[0]*len(S)+[-1]*len(D)
 r=linprog(c,A_ub=A,b_ub=rhs,A_eq=[[1]*len(S)+[0]*len(D)],b_eq=[1],bounds=(0,1),method='highs')
 print('weights',weights,'values',len(values),'S',S,'D',D,'optimal',r.success,r.x,'zero atom',1-sum(r.x[len(S):]),'sqrt uniform',1/np.sqrt(len(values)),flush=True)

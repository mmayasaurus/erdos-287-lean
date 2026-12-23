# Discover candidate trigonometric majorants for the three-site
# reciprocal block (1,1/2,1/3), scaled by 6: subset values 0,2,3,5,6,8,9,11.
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F
from math import comb
# Center at 5.5; symmetric values have cos coefficients of frequencies 1,5,7,11.
x=np.linspace(0,np.pi,50001)
S=[7,17,23,47]
D=[2,3,5,6,7,8,9,11] # possible differences: actual verify
values=[0,12,15,20,27,32,35,47];D=sorted(set(abs(a-b) for a in values for b in values)-{0})
f=np.cos(np.outer(x,S));g=np.cos(2*np.outer(x,D))-1
# weights for centered symmetric distribution of subset sums and G.
A=np.r_[np.c_[f,-g],np.c_[-f,-g],[[0]*len(S)+[1]*len(D)]]
rhs=np.r_[np.ones(2*len(x)),1]
c=[0]*len(S)+[-1]*len(D)
r=linprog(c,A_ub=A,b_ub=rhs,A_eq=[[1]*len(S)+[0]*len(D)],b_eq=[1],bounds=(0,1),method='highs')
print('differences',D,'optimal',r.success,r.x,'zero atom',1-sum(r.x[len(S):]),'sqrt uniform',1/np.sqrt(8),flush=True)

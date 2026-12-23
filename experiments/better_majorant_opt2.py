# Explore a more general majorant family: choose G with free coefficients
# G = 1-(A+B)+A cos4x+B cos6x, F as before. Optimize zero atom.
import numpy as np
from scipy.optimize import linprog
x=np.linspace(0,np.pi,20001)
f0=np.cos(2*x)*np.cos(3*x);fd=np.cos(x)-f0
g4=np.cos(4*x)-1;g6=np.cos(6*x)-1
# variables d,A,B maximize A+B, positive probabilities
mat=np.r_[np.c_[fd,-g4,-g6],np.c_[-fd,-g4,-g6],[[0,1,1]]]
rhs=np.r_[1-f0,1+f0,1]
r=linprog([0,-1,-1],A_ub=mat,b_ub=rhs,bounds=[(0,1),(0,1),(0,1)],method='highs')
print(r.success,r.x,'zero atom',1-r.x[1]-r.x[2],'old',.5-.0235/4)

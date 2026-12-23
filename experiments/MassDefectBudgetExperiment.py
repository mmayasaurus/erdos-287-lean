"""Quantify residual lattice resolution after cancellation above y.
All logarithms here are display estimates; exact denominator bit lengths used."""
from math import lcm,log10
from sympy import primerange
for M in [10**3,10**4,10**5]:
 for R in [2,4,8,16]:
  L=1; y=1
  # If |error|<M^-R, exactness follows whenever L<=M^R.
  while lcm(L,y+1)<=M**R:
   y+=1;L=lcm(L,y)
  print(M,R,'max residual threshold',y,'log10 denominator',round(log10(L),3))

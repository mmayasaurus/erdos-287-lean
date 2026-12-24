"""Conditional narrow-semiprime-component test.
For each prime p in [10000,100000], let all larger neighbors q<=p+W.
The common LCM of half-differences gives a positive integer numerator
for any nonempty chosen neighbor subset. If even the all-neighbor
numerator is less than p, no such subset can give the modular row zero.
This does NOT rule out other multiples of p.
"""
from math import lcm
from bisect import bisect_right
from sympy import primerange
P=list(primerange(10000,100101))
for W in (8,12,20,30,50,100):
    n=exact=crude=0
    for p in P:
        if p>100000: break
        diffs=[(q-p)//2 for q in P[bisect_right(P,p):bisect_right(P,p+W)]]
        d=len(diffs)
        if d<2: continue
        n+=1
        L=lcm(*diffs)
        exact+=sum(L//v for v in diffs)<p
        crude+=d*(W//2)**(d-1)<p
    print(W,n,exact,crude)

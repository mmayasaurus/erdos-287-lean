"""Exact dynamic-programming counts of gap-valid subsets on [a,M].
The second counter forbids every prime above M/2. No prime-pair assumption.
"""
from sympy import primerange
from math import log, log10
def count(a,M,forbid):
    selected,omitted=1,0
    for i in range(a+1,M+1):
        selected,omitted=(0 if i in forbid else selected+omitted),selected
    return selected
for M in (100,1000,10000,100000):
    a=(37*M)//100
    P=set(int(p) for p in primerange(M//2+1,M))
    t=count(a,M,set());u=count(a,M,P)
    print('M=',M,'large primes=',len(P),'log10 gap lists=',round(log10(t),3),
          'log10 possible exact lists after prime omission=',round(log10(u),3) if u else '-inf',
          'theory bound exact?',u*2**len(P)<=t)

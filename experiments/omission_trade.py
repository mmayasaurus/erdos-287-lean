"""Equal reciprocal mass trades among omitted sites.
Search small menus for independent splits and their blockers.
"""
from fractions import Fraction
from itertools import combinations
from random import Random
R=Random(287)
# generate 2-term decompositions of 1/n = 1/b+1/c
# from b=n+d, c=n+n*n/d, d divides n*n
def splits(n,a,M):
    for d in range(1,n+1):
        if n*n%d:continue
        b=n+d;c=n+n*n//d
        if a<b<c<M and c-b>=2:
            yield b,c
def blocks(b,c):
    return {b-1,b,b+1,c-1,c,c+1}
# canonical trade clauses restricted to actual interval ratio.
for M in (100,1000,10000):
    a=(37*M)//100
    vals=[(n,b,c) for n in range(a+1,M) for b,c in splits(n,a,M)]
    # most two-term splits need both replacements >=n; harmonic range M/a<e often rules out 6u split.
    print('M',M,'span',M-a,'splits',len(vals),'distinct targets',len({n for n,b,c in vals}))
    ns=sorted(set(n for n,b,c in vals))
    if ns:print('target range',ns[0],ns[-1],'example',vals[0])
# arbitrary pair trade is possible when smaller denominator increases to two nearer denominators; central interval [a,M] allows it

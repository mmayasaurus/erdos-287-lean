"""Repeated unit-fraction split on independent omissions.
All arithmetic identities checked by integer cross-multiplication.
No claimed new endpoint exclusion.
"""
from random import Random
from math import isqrt
R=Random(287)
def divisors(n):
    d=[]
    for k in range(1,isqrt(n)+1):
        if n%k==0:
            d.append(k)
            if k*k!=n:d.append(n//k)
    return d
def split_table(a,M):
    S={}
    for n in range(a+1,M//2+1):
        opts=[]
        # Efficient enumeration: d|n^2, d<=n; restrict d>=ceil(n^2/(M-1-n)).
        for d in divisors(n*n):
            if d>=n or d*(M-1-n)<n*n:continue
            b=n+d;c=n+n*n//d
            if not a<b<c<M or c-b<2:continue
            assert b*c==n*(b+c)
            opts.append((b,c))
        if opts:S[n]=opts
    return S
def legal(O,a,b,c):
    return not (O-{a})&{b-1,b,b+1,c-1,c,c+1}
def sample(a,M,prob=.4):
    O=set()
    for n in range(a+1,M):
        if n-1 not in O and R.random()<prob:O.add(n)
    return O
for M in (100,1000,10000):
    a=37*M//100; T=split_table(a,M)
    moves=0; hit=0; initial=0
    for _ in range(100):
        O=sample(a,M)
        initial+=len(O)
        change=True;nmove=0
        while change:
            change=False
            for n in sorted(O & T.keys()):
                for b,c in T[n]:
                    if legal(O,n,b,c):
                        O.remove(n);O.update((b,c));nmove+=1;change=True;break
                if change:break
        if nmove:hit+=1
        moves+=nmove
        assert all(n+1 not in O for n in O)
    print(M,'targets',len(T),'cases with a legal trade',hit,'total moves',moves,'initial omissions',initial,flush=True)

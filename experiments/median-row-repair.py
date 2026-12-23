"""Construct a single gap-valid list satisfying disjoint medium-prime rows.
No assertion of exact reciprocal sum, and finite sample only."""
from sympy import primerange
from math import isqrt
from fractions import Fraction
def run(M,m):
    base={a for a in range(m,M+1) if a%2}|{m,M}
    added=set(); ok=fail=full=0; total=0
    primes=list(primerange(isqrt(M)+1, int(M**(2/3)*0.2)+1))
    for p in primes:
        row=list(range((m+p-1)//p*p,M+1,p))
        selected=[a for a in row if a in base]
        reserve=[a for a in row if a not in base]
        target=-sum(pow(a//p,-1,p) for a in selected)%p
        weights=[pow(a//p,-1,p) for a in reserve]
        mask=(1<<p)-1
        H=[1]
        for w in weights:
            x=H[-1]; H.append(x|((x<<w)|(x>>(p-w)))&mask)
        full+=H[-1]==mask
        if not ((H[-1]>>target)&1):
            fail+=1;continue
        T=target;take=[]
        for i in range(len(weights),0,-1):
            if (H[i-1]>>T)&1:continue
            take.append(reserve[i-1]);T=(T-weights[i-1])%p
        assert T==0 and not(set(take)&added)
        added.update(take);ok+=1
    final=base|added
    assert all(a in final or a+1 in final for a in range(m,M))
    for p in primes:
        if sum(pow(a//p,-1,p) for a in range((m+p-1)//p*p,M+1,p) if a in final)%p:total+=1
    assert total==fail
    print(M,m,'rows',len(primes),'repaired',ok,'all-residue rows',full,'failed',fail,'added',len(added),'added mass',sum(1/a for a in added),flush=True)
for M in (10000,100000,1000000,4000000):
    for alpha in (.2,.37):
        run(M,int(M*alpha))

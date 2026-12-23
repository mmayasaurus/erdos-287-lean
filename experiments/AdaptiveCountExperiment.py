from sympy import primerange
from collections import Counter
from math import ceil,log2
def low_counts(p,ws,b):
    bits=b+1; mask=(1<<(bits*p))-1; low=sum(((1<<b)-1)<<(bits*i) for i in range(p));a=1
    for w in ws:
        s=bits*w;a=(a+((a<<s)&mask)+(a>>(bits*p-s)))&low
    return [(a>>(bits*i))&((1<<b)-1) for i in range(p)]
stats=Counter()
for p in primerange(101,1000):
    for n in (10,15,20,30):
        ws=[pow(j,-1,p) for j in range(1,n+1)]
        # try from entropy-based estimate, step until no carries
        start=max(1,n-int(log2(p)))
        for b in range(start,n+2):
            vals=low_counts(p,ws,b);total=sum(vals);assert total<=2**n
            assert (2**n-total)%(1<<b)==0
            if total==2**n: break
        assert all(x<1<<b for x in vals)
        stats['rows']+=1;stats['saved_bits']+=n+1-b
        stats['one_extra_bit']+=b<=start+1
        stats['zero_entries']+=vals.count(0)
        stats['max_peak'] = max(stats['max_peak'],max(vals))
print(dict(stats),'mean saved bits',stats['saved_bits']/stats['rows'])

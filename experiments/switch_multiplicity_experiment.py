from fractions import Fraction
from collections import Counter
from math import gcd
for K in (30,100,300,1000):
 C=Counter(Fraction(v-u,u*v) for u in range(1,K) for v in range(u+1,K+1))
 m=max(C.values()); winners=[(str(x),n) for x,n in C.items() if n==m][:5]
 adj=[Fraction(1,u*(u+1)) for u in range(1,K)]
 assert len(set(adj))==K-1
 print(K,len(C),m,winners)

from math import lcm
from sympy import factorint
from functools import reduce
for L,H in [(7,18),(8,19),(5,15)]:
 D=lcm(*range(L,H+1));W=[D//c for c in range(L,H+1)]
 N={0}
 for w in W:N|={x+w for x in N}
 F=set()
 for n in N-{0}:F.update(factorint(n).keys())
 print(L,H,'distinct weights',len(N),'exceptional primes',len(F),'max',max(F))

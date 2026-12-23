from sympy import primerange
from collections import Counter
def exact(p,ws,t):
 b=len(ws)+1;mask=(1<<(p*b))-1;a=1
 for w in ws:
  s=b*w;a+=((a<<s)&mask)|(a>>(p*b-s))
 return (a>>(b*t))&((1<<b)-1)
stats=Counter()
for p in primerange(17,1200):
 for k in range(4,min(p,31)):
  ws=[pow(j,-1,p) for j in range(1,k+1)]
  t=sum(ws)*pow(2,-1,p)%p
  n=exact(p,ws,t);c=exact(p,ws[1:],(t-ws[0])%p)
  assert n==2*c
  stats['tested']+=1
  if n:stats['positive']+=1
  else:stats['zero']+=1
  if c%2:stats['half_odd']+=1
  if c%8:stats['half_nonzero_mod8']+=1
  if c%16:stats['half_nonzero_mod16']+=1
print(dict(stats))

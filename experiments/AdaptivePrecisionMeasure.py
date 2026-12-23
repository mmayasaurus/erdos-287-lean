# Exact peak bound from convolution of two independent halves:
# max_x (A*B)(x) <= min(max(A)*sum(B),max(B)*sum(A)).
# A stronger Cauchy-Schwarz bound sqrt(sum A^2 * sum B^2).
from math import isqrt,ceil,log2
from sympy import primerange
from collections import Counter
def exact(p,ws):
 a=1;b=len(ws)+1;mask=(1<<(p*b))-1
 for w in ws:
  s=w*b;a+=((a<<s)&mask)|(a>>(p*b-s))
 return [(a>>(b*i))&((1<<b)-1) for i in range(p)]
st=Counter()
for p in primerange(101,1000):
 for n in (10,15,20,30):
  ws=[pow(j,-1,p) for j in range(1,n+1)]
  A=exact(p,ws[:n//2]);B=exact(p,ws[n//2:]);C=exact(p,ws)
  cb=isqrt(sum(a*a for a in A)*sum(b*b for b in B))
  lb=min(max(A)*sum(B),max(B)*sum(A))
  peak=max(C);assert peak<=cb and peak<=lb
  bound=min(cb,lb)
  st['rows']+=1;st['optimal_bits']+=peak.bit_length();st['bound_bits']+=bound.bit_length();st['naive_bits']+=n+1
  st['bound_optimal']+=bound.bit_length()==peak.bit_length()
  st['bound_within1']+=bound.bit_length()<=peak.bit_length()+1
print(dict(st))

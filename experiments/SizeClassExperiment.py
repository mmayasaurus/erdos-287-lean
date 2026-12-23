from random import Random
from time import perf_counter
from math import gcd
def lift(ws,p,q):
 return [w+p*((1-w)*pow(p,-1,q)%q) for w in ws]
def packed(P,ws,b):
 bits=b+1; mask=(1<<(P*bits))-1; low=sum(((1<<b)-1)<<(bits*i) for i in range(P));a=1
 for w in ws:
  s=w*bits;a=(a+(((a<<s)&mask)|(a>>(P*bits-s))))&low
 return [(a>>(bits*i))&((1<<b)-1) for i in range(P)]
def exact_by_size(p,ws):
 A=[[1]+[0]*(p-1)]+[[0]*p for _ in ws]
 for i,w in enumerate(ws):
  for j in range(i+1,0,-1):A[j]=[x+A[j-1][(t-w)%p] for t,x in enumerate(A[j])]
 return A
p=449;ws=[pow(j,-1,p) for j in range(11,49) if j not in (16,48)]
A=exact_by_size(p,ws)
for q in (3,5,7,11,37):
 t=perf_counter();v=lift(ws,p,q);P=p*q;b=25 if q>=5 else 26
 z=packed(P,v,b);elapsed=perf_counter()-t
 assert sum(z)==2**len(ws)
 expected=[[sum(A[j][r] for j in range(k,len(A),q)) for r in range(p)] for k in range(q)]
 for k in range(q):
  for r in range(p):assert expected[k][r]==z[r+p*((k-r)*pow(p,-1,q)%q)]
 print(q,'all',P,'counts exact, peak',max(z),'bits',b,'seconds',round(elapsed,3))

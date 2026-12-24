from math import lcm
from time import perf_counter
# Numeric benchmark for exact two-boundary composition; does not assert speedup.
for m in [1001,10007,30030]:
 a,b=100,219;D=lcm(*range(a,b+1));mask=(1<<m)-1
 def rotate(X,r):return ((X<<r)&mask)|(X>>(m-r))
 def block(a,b,out):
  P,Q=(1,0) if out else (0,1)
  for d in range(b,a-1,-1):
   R=rotate(P,D//d%m);P,Q=R|Q,R
  return P,Q
 def compose(X,Y):
  acc=0
  while X:
   b=X&-X;r=b.bit_length()-1;X^=b
   acc|=rotate(Y,r)
   if acc==mask:break
  return acc
 t=perf_counter();V=block(a,b,True)[0];direct=perf_counter()-t
 t=perf_counter();k=(a+b)//2
 U=compose(block(a,k,False)[0],block(k+1,b,True)[1])|compose(block(a,k,True)[0],block(k+1,b,True)[0]);join=perf_counter()-t
 assert U==V
 print(m,V.bit_count(),round(direct,6),round(join,6))

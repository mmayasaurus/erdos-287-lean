"""Measure exact local feasibility of residue correction by deletions,
with or without a no-adjacent-deletions restriction. Pure combinatorial
test of a Croot-inspired repair stage, not an analytic claim."""
from math import lcm
from collections import Counter
from sympy import primerange
def test(a,b):
 Z=set();rows=[]
 for p in primerange(2,b+1):
  q=p
  while q*p<=b:q*=p
  L=list(range((a+q-1)//q*q,b+1,q))
  if len(L)==1:Z.add(L[0])
 return Z
# In the all-small-prime residual, compare unrestricted subset-sum
# support with the gap-path support after removing forbidden sites.
def scan(a,b):
 D=lcm(*range(a,b+1))
 # select 1 (mod q) target as full unit sum D, remove singleton
 # omissions that don't already conflict
 Z=test(a,b)
 if a in Z or b in Z or any(d+1 in Z for d in Z):return 'direct'
 for p in [2,3,5,7,11,13,17,19,23,29,31,37,41,43]:
  q=p
  while D%(q*p)==0 and q*p<=10000:q*=p
  M=(1<<q)-1;S=1;I=1;O=0
  for d in range(a,b+1):
   x=D//d%q
   if d not in Z:S=(S|((S<<x)|(S>>(q-x))))&M
   J=I|O
   I,O=(((J<<x)|(J>>(q-x)))&M if d not in Z else 0,I if d not in {a,b} else 0)
  if S>>(D%q)&1 and not (I|O)>>(D%q)&1:return ('gap',q)
 return 'pass'
if __name__=='__main__':
 s=Counter();examples=[]
 for a in range(60,1001,19):
  for b in range(round(1.5*a),round(2.9*a),max(1,a//10)):
   r=scan(a,b);s[r if isinstance(r,str) else r[0]]+=1
   if not isinstance(r,str) and len(examples)<10:examples.append((a,b,r))
 print(s,examples)

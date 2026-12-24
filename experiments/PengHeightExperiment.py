"""Small exact exploration of Peng's pairwise difference divisor
cliques. Distinct 2-adic levels give a universal exponential barrier.
Find minimal max for small cliques without requiring Peng's group geometry."""
from functools import lru_cache
from math import gcd
def witness(H,k):
 ns=list(range(1,H+1))
 N={a:[b for b in range(a+1,min(H,2*a)+1) if a%(b-a)==0] for a in ns}
 def rec(ch,C):
  if len(ch)==k:return ch
  if len(ch)+len(C)<k:return
  for i,a in enumerate(C):
   if len(ch)+len(C)-i<k:break
   S=set(N[a])
   w=rec(ch+[a],[b for b in C[i+1:] if b in S])
   if w:return w
 for a in ns:
  w=rec([a],N[a])
  if w:return w
for k in range(2,7):
 lo,hi=2**(k-1),2**(k-1)
 while hi<=15000 and not witness(hi,k):hi*=2
 if hi>15000:print(k,'none below',hi//2,flush=True);break
 while lo<hi:
  m=(lo+hi)//2
  if witness(m,k):hi=m
  else:lo=m+1
 print(k,lo,witness(lo,k),flush=True)

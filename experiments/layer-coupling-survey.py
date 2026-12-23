"""Test where joint valuation layers beat independent tests on small intervals.
Only explores finite fixtures in existing coverage, with exact mod arithmetic."""
from math import lcm
from itertools import product
def gap_masks(k):
 def rec(i,prev,bits):
  if i==k-1:yield bits|(1<<i);return
  yield from rec(i+1,1,bits|(1<<i))
  if prev:yield from rec(i+1,0,bits)
 yield from rec(1,1,1)
def calc(a,b):
 L=lcm(*range(a,b+1));w=[L//d for d in range(a,b+1)]
 if L%36:return None
 n=[0]*4
 for mask in gap_masks(len(w)):
  residue=sum(x for i,x in enumerate(w) if mask>>i&1)
  n[0]+=residue%6==0
  n[1]+=residue%12==0
  n[2]+=residue%18==0
  n[3]+=residue%36==0
 return n
tot=0; examples=[]; both=0
for a in range(2,101):
 for span in range(4,18):
  b=a+span;t=calc(a,b)
  if t is None:continue
  tot+=1
  if t[1] and t[2]:
   both+=1
   if not t[3]:examples.append((a,b,t))
print('intervals',tot,'separate extensions both possible',both,'joint contradiction',len(examples))
print('examples',examples[:30])

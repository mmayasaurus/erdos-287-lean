#!/usr/bin/env python3
"""Exact prime/top-prime-power row propagation over intervals; no full-proof claim."""
from math import lcm,isqrt
from collections import deque,Counter
import sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 10000
sieve=bytearray(b'\1')*(N+1); sieve[:2]=b'\0\0'
for i in range(2,isqrt(N)+1):
 if sieve[i]: sieve[i*i::i]=b'\0'*((N-i*i)//i+1)
primes=[i for i in range(2,N+1) if sieve[i]]
def solve(a,M,use_powers):
 rows=[]; forced=set(); imp={}; direct_kept=set()
 for p in primes:
  if p>M:break
  H=p
  if use_powers:
   while H*p<=M:H*=p
  lo=(a+H-1)//H; hi=M//H
  if hi-lo+1>14 or lo>hi:continue
  cs=list(range(lo,hi+1)); A=lcm(*cs); w=[A//c for c in cs]
  sites=[H*c for c in cs]; n=len(cs)
  if sum(w)<p: masks=[0]
  else:
   # Enumerate only subsets with the required residue.
   sums=[0]
   for x in w:sums += [v+x for v in sums]
   masks=[m for m,v in enumerate(sums) if v%p==0]
  union=0
  for m in masks: union|=m
  for i,s in enumerate(sites):
   if not (union>>i&1):forced.add(s)
   else:
    cond=0
    for m in masks:
     if m>>i&1:cond|=m
    for j,t in enumerate(sites):
     if not(cond>>j&1) and union>>j&1:imp.setdefault(s,set()).add(t)
 if a in forced or M in forced:return 0
 if any(v+1 in forced for v in forced):return 0
 q=deque((s,0) for s in forced); depth=0
 while q:
  s,k=q.popleft()
  for t in [s-1,s+1]:
   if t==a-1 or t==M+1:continue
   for u in imp.get(t,()):
    if u in forced:continue
    depth=max(depth,k+1)
    if u==a or u==M or u-1 in forced or u+1 in forced:return k+1
    forced.add(u);q.append((u,k+1))
 return None
c=Counter(); examples=[]
for M in range(100,N+1,13):
 for a in [M//3, (M*31+99)//100, M//4]:
  if a<2:continue
  p=solve(a,M,False); q=solve(a,M,True)
  c[p,q]+=1
  if p is None and q is not None and len(examples)<10:examples.append((a,M,p,q))
print('comparison (prime-only closure depth, top-power closure depth):',c)
print('examples prime-only inconclusive and power rows reject',examples)

from math import lcm,isqrt
import sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 10000
sieve=bytearray(b'\1')*(N+1);sieve[:2]=b'\0\0'
for i in range(2,isqrt(N)+1):
 if sieve[i]:sieve[i*i::i]=b'\0'*((N-i*i)//i+1)
ps=[i for i in range(2,N+1) if sieve[i]]
best=None;total=0
for M in range(503,N+1,17):
 a=(M*31+99)//100
 row={}; force={}; implications={}
 for p in ps:
  if p>M:break
  H=p
  while H*p<=M:H*=p
  lo,hi=(a+H-1)//H,M//H
  if hi-lo+1>14 or lo>hi:continue
  cs=list(range(lo,hi+1));A=lcm(*cs);ws=[A//c for c in cs];sites=[H*c for c in cs];r=(p,H,lo,hi)
  if sum(ws)<p:masks=[0]
  else:
   sums=[0]
   for w in ws:sums += [x+w for x in sums]
   masks=[m for m,x in enumerate(sums) if x%p==0]
  union=0
  for m in masks:union|=m
  for i,s in enumerate(sites):
   if not(union>>i&1):force.setdefault(s,[]).append(r)
   else:
    cond=0
    for m in masks:
     if m>>i&1:cond|=m
    for j,t in enumerate(sites):
     if not(cond>>j&1) and union>>j&1:
      implications.setdefault(s,[]).append((t,r))
 for s,rs in force.items():
  for t in [s-1,s+1]:
   for u,r in implications.get(t,[]):
    for v in [u-1,u+1]:
     for r0 in rs:
      for r2 in force.get(v,[]):
       if len({r0[0],r[0],r2[0]})!=3 or all(p==H for p,H,_,_ in (r0,r,r2)):continue
       A=max(H*(lo-1)+1 for p,H,lo,hi in (r0,r,r2))
       B=min(H*(hi+1)-1 for p,H,lo,hi in (r0,r,r2))
       left=min(s,t,u,v);right=max(s,t,u,v)
       if left<A or B<right:continue
       score=(left-A+1)*(B-right+1)
       total+=1
       if best is None or score>best[0]:
        best=(score,A,B,left,right,(s,t,u,v),(r0,r,r2),a,M)
print('power-containing three-row certificates:',total,'best',best)

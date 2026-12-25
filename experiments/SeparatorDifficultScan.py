from math import lcm,gcd,isqrt
from collections import defaultdict
def primes(n):
 p=[True]*(n+1);p[0]=p[1]=False
 for i in range(2,isqrt(n)+1):
  if p[i]:p[i*i:n+1:i]=[False]*((n-i*i)//i+1)
 return [i for i,v in enumerate(p) if v]
def forbidden(a,b,ps):
 F=set()
 for p in ps:
  if p>b:break
  q=p
  while q*p<=b:q*=p
  while q:
   sites=[x for x in range((a+q-1)//q*q,b+1,q) if x% (q*p)!=0]
   if len(sites)==1:F.add(sites[0]);break
   if sites:break
   if q==1:break
   q//=p
 return F
def ordergreedy(a,b,F):
 S=set(range(a,b+1));P=set();L=1;order=[]
 # omit forced primes early, then neighbor constraints, then reduce grids
 while S:
  cand=[]
  for d in S:
   Q=S-{d};L1=lcm(L,d);g=gcd(L1,lcm(*Q) if Q else 1)
   width=sum(int(e-1 in P or e+1 in P or e-1==d or e+1==d) for e in Q)
   cand.append((0 if d in F else 1,g.bit_length()+width,d))
  _,_,d=min(cand);order.append(d);S.remove(d);P.add(d);L=lcm(L,d)
 return order
def solve(a,b,order,prune=True,cap=100000):
 Q=set(order);L=1;G=1;states={(0,0)};peak=1;rawpeak=1;removed=0;stage=0
 for d in order:
  Q.remove(d);L=lcm(L,d);H=gcd(L,lcm(*Q) if Q else 1);nxt=set();bit=1<<(d-a)
  for k,m in states:
   for x in [0,1]:
    if not x and (d in (a,b) or m&bit):continue
    n=H*(k*d+G*x)
    if n%(G*d):continue
    w=n//(G*d)
    if w>H:continue
    mm=m&~bit
    if not x:
     for e in [d-1,d+1]:
      if e in Q:mm|=1<<(e-a)
    nxt.add((w,mm))
  rawpeak=max(rawpeak,len(nxt))
  if prune:
   group=defaultdict(list)
   for k,m in nxt:group[k].append(m)
   states=set()
   for k,ms in group.items():
    kept=[]
    for m in sorted(ms,key=int.bit_count):
     if not any(n&m==n for n in kept):kept.append(m);states.add((k,m))
   removed+=len(nxt)-len(states)
  else:states=nxt
  G=H;peak=max(peak,len(states));stage+=1
  if not states:return False,peak,rawpeak,removed,stage
  if peak>cap:return None,peak,rawpeak,removed,stage
 return (1,0) in states,peak,rawpeak,removed,stage
if __name__=='__main__':
 ps=primes(1500);cases=[]
 for a in range(10,450):
  for b in range((272*a)//100, min(1500,(4*a)),max(1,a//15)):
   F=forbidden(a,b,ps)
   if a in F or b in F or any(d+1 in F for d in F):continue
   cases.append((b-a,a,b,len(F)))
 print('survive individual unique-valuation test',len(cases),flush=True)
 for _,a,b,n in sorted(cases)[:25]+sorted(cases,reverse=True)[:3]:
  F=forbidden(a,b,ps);o=ordergreedy(a,b,F)
  print(a,b,n,'pruned',solve(a,b,o),'unpruned',solve(a,b,o,False),flush=True)

from fractions import Fraction
from math import gcd,lcm
import itertools,random
def leaf(A, selected):
 return bool(selected)
def solve(a,b,order):
 # exact incremental mass+forced masks using local boundary grids.
 D=set(range(a,b+1));P=set(); states={(0,0)}
 L=1; R=lcm(*D); G=1;peak=1
 for d in order:
  P.add(d);D.remove(d);L=lcm(L,d);R=lcm(*D) if D else 1;H=gcd(L,R)
  nxt=set()
  # physical frontier stores only selection requirements on future sites
  bit=1<<(d-a)
  for k,m in states:
   for x in [0,1]:
    if not x and (d in (a,b) or m&bit):continue
    q=k*d+G*x
    n=q*H
    if n%(G*d):continue
    w=n//(G*d)
    if w>H:continue
    mm=m&~bit
    if not x:
     for e in [d-1,d+1]:
      if e in D:mm|=1<<(e-a)
    nxt.add((w,mm))
  states=nxt;G=H;peak=max(peak,len(states))
 return (1,0) in states,peak
def brute(a,b):
 ds=range(a,b+1);D=lcm(*ds);return any(sum(D//d for d,x in zip(ds,mask) if x)==D for mask in itertools.product([0,1],repeat=b-a+1) if mask[0] and mask[-1] and all(x or y for x,y in zip(mask,mask[1:])))
r=random.Random(287);n=0
for a in range(2,21):
 for b in range(a+2,a+13):
  o=list(range(a,b+1));r.shuffle(o);v,_=solve(a,b,o);assert v==brute(a,b);n+=1
print(n,'arbitrary order cases match exact brute force')
for a,b in [(10,27),(24,65),(30,84),(100,280)]:
 o=list(range(a,b+1))
 # choose next site to minimize shared denominator grid bit length plus width
 S=set(o);P=set();L=1;greedy=[]
 while S:
  cand=[]
  for d in S:
   Q=S-{d};L1=lcm(L,d);g=gcd(L1,lcm(*Q) if Q else 1)
   width=sum(int(e-1 in P or e+1 in P or e-1==d or e+1==d) for e in Q)
   cand.append((g.bit_length()+width,d))
  _,d=min(cand);greedy.append(d);S.remove(d);P.add(d);L=lcm(L,d)
 if b<=84:
  print(a,b,'natural',solve(a,b,o),'greedy',solve(a,b,greedy),flush=True)

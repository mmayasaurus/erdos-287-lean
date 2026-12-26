from itertools import combinations
from math import gcd,lcm
from random import Random
rng=Random(287)
# random gap-safe sparse pools; any row defined by an arbitrary selected subpool of sites
def row(S,R):
 R=sorted(R&S)
 if not R or len(R)>15:return
 C=lcm(*R);D=lcm(*(S-set(R)));mod=C//gcd(C,D)
 if mod==1:return
 sums=[0]
 for n in R:sums += [v+C//n for v in sums]
 mask=0
 for i,N in enumerate(sums):
  if N%mod==0:mask|=i
 rm={n for j,n in enumerate(R) if not mask>>j&1}
 return C,D,mod,rm
def gapok(S,a,M):return a in S and M in S and all(n in S or n+1 in S for n in range(a,M))
for z in range(200000):
 a=rng.randrange(10,70);M=rng.randrange(2*a,3*a+10)
 S={a,M};n=a
 while n<M-1:
  n+=rng.choice([1,1,2]);S.add(n)
 if not gapok(S,a,M):continue
 # arbitrary row by divisor
 Qs=range(2,min(40,M))
 rows={Q:{n for n in S if n%Q==0} for Q in Qs}
 before={Q:row(S,R) for Q,R in rows.items()}
 for Q,h in before.items():
  if not h or not h[3] or not gapok(S-h[3],a,M):continue
  S1=S-h[3]
  for T in Qs:
   if T==Q:continue
   h0=before[T];
   if h0 and not gapok(S-h0[3],a,M):continue
   h1=row(S1,rows[T])
   if h1 and h1[3]-(h0[3] if h0 else set()) and (not h0 or h1[2]>h0[2]) and not gapok(S1-h1[3],a,M):
    print(dict(a=a,M=M,S=sorted(S),Q=Q,T=T,first=h,second_before=h0,second_after=h1));quit()
 if z%1000==0:print('progress',z,flush=True)

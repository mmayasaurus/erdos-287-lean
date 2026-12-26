from math import gcd,lcm,isqrt
from random import Random
rng=Random(287)
def primes(n):
 s=bytearray(b'\1')*(n+1);s[:2]=b'\0\0'
 for p in range(2,isqrt(n)+1):
  if s[p]:s[p*p:n+1:p]=b'\0'*(((n-p*p)//p)+1)
 return [p for p in range(2,n+1) if s[p]]
ps=primes(2000)
def row(S,Q):
 R=[n for n in sorted(S) if n%Q==0]
 if not R or len(R)>16:return
 C=lcm(*R);D=lcm(*(S-set(R)));mod=C//gcd(C,D)
 if mod==1:return
 w=[C//n for n in R];sums=[0]
 for x in w:sums += [y+x for y in sums]
 mask=0
 for i,N in enumerate(sums):
  if N%mod==0:mask|=i
 rm={n for i,n in enumerate(R) if not mask>>i&1}
 return Q,C,D,mod,rm
def gapok(S,a,M):return a in S and M in S and all(n in S or n+1 in S for n in range(a,M))
# Random gap-safe branch pools with many omitted multiples of a small power, preserving some special sites.
for z in range(100000):
 M=rng.randrange(80,700);a=rng.randrange(M//5,M//2)
 q=rng.choice([2,3,4,5,7,8,9,11,13,16]);P=rng.choice([p for p in ps if p*p>M and p<M//3])
 S={n for n in range(a,M+1) if n%q or n%P==0}
 if not gapok(S,a,M):continue
 qs=[]
 for p in ps:
  if p>M:break
  Q=p
  while Q*p<=M:Q*=p
  while Q>1:
   if 2<=sum(n%Q==0 for n in S)<=16:qs.append(Q)
   Q//=p
 # Prefer cases with strengthened row before/after, while no immediate geometric contradiction.
 for Q in qs:
  h=row(S,Q)
  if not h or not h[4] or not gapok(S-h[4],a,M):continue
  S1=S-h[4]
  for T in qs:
   if T==Q:continue
   h0=row(S,T);h1=row(S1,T)
   # Compare extra pruned site; new row should become stronger by actual modulus.
   if h1 and h1[4]-(h0[4] if h0 else set()) and (not h0 or h1[3]>h0[3]):
    if not gapok(S1-h1[4],a,M):
     print(dict(a=a,M=M,branchp=P,q=q,first=h,second_before=h0,second_after=h1),flush=True);quit()
 if z%1000==0:print('progress',z,flush=True)

from math import lcm,gcd,isqrt
def primes(n):
 s=bytearray(b'\1')*(n+1);s[:2]=b'\0\0'
 for p in range(2,isqrt(n)+1):
  if s[p]:s[p*p:n+1:p]=b'\0'*(((n-p*p)//p)+1)
 return [p for p in range(2,n+1) if s[p]]
ps=primes(5000)
# Scan prime row cofactor ranges; branch removing maximal q-power in complementary sites.
for p in ps:
 if p<17:continue
 if p>1000:break
 for u in range(1,12):
  for v in range(u+7,min(u+14,p)):
   C=lcm(*range(u,v+1))
   w=[C//j for j in range(u,v+1)]
   sums=[0]
   for x in w:sums += [y+x for y in sums]
   old=[x for x in sums[1:] if x%p==0]
   if not old:continue
   for q in ps:
    if q>v:break
    if C%q:continue
    Q=q
    while C%(Q*q)==0:Q*=q
    if not all(n%(p*(Q))!=0 for n in []):continue
    if any(x%(p*q)==0 for x in old):continue
    a=p*u-1;M=p*v+1
    if a%Q==0 or M%Q==0:continue
    R=[n for n in range(a,M+1) if n%p==0]
    T={n for n in range(a,M+1) if n%p and n%Q==0}
    H=set(range(a,M+1))-T-set(R)
    def allowed(m):
     S=H|{n for i,n in enumerate(R) if m>>i&1}
     return all(n in S or n+1 in S for n in range(a,M))
    if not any(N%p==0 and allowed(m) for m,N in enumerate(sums) if m):continue
    D=lcm(*(H));G=gcd(C,D)
    if any(x%(p*(C//G))==0 for x in old):continue
    print(dict(a=a,M=M,p=p,q=q,Q=Q,R=R,C=C,D=D,G=G,passing=old,count=len(old)),flush=True);quit()
print('none')

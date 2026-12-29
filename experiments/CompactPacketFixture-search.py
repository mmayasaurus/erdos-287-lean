import math,itertools
a,M=350,1600
def isp(p):return p>1 and all(p%d for d in range(2,math.isqrt(p)+1))
rows={}; ban={}
for p in range(2,M+1):
 if not isp(p):continue
 e=1
 while p**(e+1)<=M:e+=1
 q=p**e
 U=list(range((a+q-1)//q,M//q+1))
 if not U or len(U)>16:continue
 C=math.lcm(*U);w=[C//j for j in U]
 masks=[k for k in range(1<<len(U)) if sum(w[i] for i in range(len(U)) if k>>i&1)%p==0]
 if len(masks)==1 or len(masks)<(1<<len(U)):
  sites=[q*j for j in U]; rows[p]=(e,sites,masks)
  ban[p]={n for i,n in enumerate(sites) if all(not(k>>i&1) for k in masks)}
def conflict(ps):
 no=set().union(*(ban[p] for p in ps))
 yes={a,M}
 if yes&no or any(x+1 in no for x in no):return None
 events=[]
 while 1:
  new=False
  for n in sorted(no):
   for x in [n-1,n+1]:
    if a<=x<=M and x not in yes:
     if x in no:return events+[('gap',n,x)]
     yes.add(x);new=True;events.append(('gap',n,x))
  for p in ps:
   e,ss,ms=rows[p]; my=sum(1<<i for i,x in enumerate(ss) if x in yes); mn=sum(1<<i for i,x in enumerate(ss) if x in no)
   m=[k for k in ms if k&my==my and k&mn==0]
   if not m:return events+[('row',p,ss,[x for x in ss if x in yes],[x for x in ss if x in no],ms)]
   for i,x in enumerate(ss):
    if x not in yes and all(k>>i&1 for k in m):
     yes.add(x);new=True;events.append(('yes',p,x))
    if x not in no and all(not(k>>i&1) for k in m):
     no.add(x);new=True;events.append(('no',p,x))
   if yes&no:return events+[('both',list(yes&no))]
  if not new:return None
# first look at one cancellable row receiving forced neighbors from two other primes
for p,(e,ss,ms) in rows.items():
 if len(ms)<2:continue
 cand=[q for q in rows if q!=p and any(x-1 in ban[q] or x+1 in ban[q] for x in ss)]
 for q,r in itertools.combinations(cand,2):
  if conflict([p,q]) or conflict([p,r]) or conflict([q,r]):continue
  h=conflict([p,q,r])
  if h:
   print('HIT',p,q,r,rows[p],rows[q],rows[r],h);raise SystemExit
print('none')

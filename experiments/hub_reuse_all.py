"""Harvest all known prime hubs and seek an overlapping certificate.
Uses the old exact modular numerator budget and exact half-order witnesses.
"""
import json,math,gmpy2 as g, multiprocessing as mp,sys,bisect
from pathlib import Path
from sympy import primerange
latest=json.load(open(sys.argv[1]));M=int(latest['U']);m=latest['m'];name=sys.argv[2]
P=list(primerange(3,15000))
hubs=set()
for f in Path('.').glob('*hit.json'):
 try:j=json.load(open(f))
 except Exception:continue
 if isinstance(j,dict) and 't' in j and 'tq' in j and j.get('m')==m:hubs.update((j['t'],j['tq']))
for f in Path('.').glob('*hub_search.log'):
 for line in open(f):
  try:j=json.loads(line)
  except Exception:continue
  if isinstance(j,dict):hubs.update(j.get('hubs',[]))
print('hubs',len(hubs),flush=True)
D=1;S=0;B=[0]
for k in range(1,18001):
 old=D;D=math.lcm(D,k);S=S*(D//old)+D//k;B.append(S)
def work(t):
 p=(t<<m)+1;K=bisect.bisect_left(B,p)-1
 lo=max(1,(M*5000//13590)//p-1);hi=min((M-1)//p,K*5000//13590+1)
 cand=[]
 for a in range(lo,hi+1):
  for b in (a-1,a+1):
   if b<=0 or t*a%b:continue
   tq=t*a//b;q=(tq<<m)+1;n=min(a*p,b*q)
   if n>M:continue
   l=bisect.bisect_left(B,q)-1
   U=min(13590*(n//5000),(K+1)*p-1,(l+1)*q-1)
   if U<=M:continue
   if any(q%z==0 for z in P):continue
   cand.append((U,n,a,b,tq,q))
 cand.sort(reverse=True)
 print('hub',str(t)[:8],'candidates',len(cand),flush=True)
 for i,(U,n,a,b,tq,q) in enumerate(cand):
  if not g.is_prime(q,10):continue
  wp=wq=None
  for w in range(2,10000):
   if wp is None and g.powmod(w,(p-1)//2,p)==p-1:wp=w
   if wq is None and g.powmod(w,(q-1)//2,q)==q-1:wq=w
   if wp and wq:return dict(status='HIT',t=t,tq=tq,m=m,a=a,b=b,wp=wp,wq=wq,k=U//p,l=U//q,n=str(n),U=str(U))
 print('done hub',str(t)[:8],len(cand),flush=True)
 return None
if __name__=='__main__':
 with mp.Pool(min(6,len(hubs))) as pool:
  for r in pool.imap_unordered(work,hubs):
   if r:
    json.dump(r,open(name,'w'));print('HIT',r['a'],r['b'],flush=True);break

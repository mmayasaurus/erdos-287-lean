"""Build closure of binary-row presence/absence from gap adjacency
and unique remaining prime-power levels. Exact necessary constraints,
no endpoint requirements. Compare with ordinary singleton-only closure."""
from PacketConflictExperiment import patterns
from sympy import primerange
from math import isqrt
from collections import defaultdict,deque,Counter
def run(a,b,binary=True,ties=True):
 groups=[];member={};Z=set();reasons={};trace=[]
 pows=[]
 for p in [2,3,5,7]:
  q=p
  while q<=b:
   if q>=2:pows.append((p,q,list(range(((a+q-1)//q)*q,b+1,q))))
   q*=p
 # restrict to top large-prime binary rows
 if binary:
  for p in primerange(isqrt(b)+1,b+1):
   lo=(a+p-1)//p;hi=b//p
   if lo>hi:continue
   P=patterns(p,lo,hi)
   if P is None:continue
   k=len(groups);ds=[p*j for j in P];groups.append(ds)
   for d in ds:member[d]=k
   for j in range(lo,hi+1):
    if j not in P:Z.add(p*j);reasons[p*j]=('row',p)
 O=set();todo=deque()
 def mark(x,val,why):
  if x<a or x>b:return False
  if val==1:
   if x in Z:raise ValueError((x,why,reasons.get(x)))
   if x in O:return False
   O.add(x)
  else:
   if x in O:raise ValueError((x,why,reasons.get(x)))
   if x in Z:return False
   Z.add(x)
  reasons[x]=why;todo.append((x,val));trace.append((x,val,why));return True
 try:
  for z in sorted(Z):todo.append((z,0))
  while True:
   while todo:
    x,v=todo.popleft()
    if ties and x in member:
     for y in groups[member[x]]:mark(y,v,('packet',x,v))
    if not v:
     for y in (x-1,x+1):mark(y,1,('gap',x))
   change=False
   for p,q,L in pows:
    # only one active site at a prime-power level: mandatory omission.
    # If other active sites at higher levels exist they are multiples here.
    rem=[x for x in L if x not in Z]
    if len(rem)==1:change|=mark(rem[0],0,('unique',p,q))
   if not change:break
 except ValueError as e:return 'conflict',trace,e.args[0]
 return 'pass',trace,(len(O),len(Z))
if __name__=='__main__':
 stats=Counter();best=(0,None)
 for a in range(500,5001,67):
  for b in range(round(2.3*a),round(3.0*a),max(1,a//15)):
   basic=run(a,b,False);r=run(a,b)
   stats['intervals']+=1
   if basic[0]=='pass':
    if r[0]=='conflict':
     stats['new']+=1
     if len(r[1])<100:print('HIT',a,b,len(r[1]),r[2],flush=True)
    else:
     stats['pass']+=1
     activ=sum(x[2][0]=='packet' for x in r[1])
     if activ>best[0]:best=(activ,(a,b,r[2]))
   else:stats['base']+=1
  if a%3==0:print(a,stats,best,flush=True)
 print('FINAL',stats,best)

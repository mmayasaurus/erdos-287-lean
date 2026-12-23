# An ordinary second moment condition does not force the signed kernel
# to be trivial: seek a norm-nine symmetric pair mixture whose first two
# moments vanish, while avoiding cancellations.
from collections import defaultdict
p=331;seen={}
for a in range(1,(p+1)//2):
 for b in range(a,(p+1)//2):
  s=(a*a+b*b)%p
  if s in seen:
   c,d=seen[s]
   if len({a,b,c,d})==4:
    print('second-moment-invisible pair',a,b,c,d,s);break
  else:seen[s]=(a,b)
 else:continue
 break
# Test on same Rosa 331 ordinary row family and bounded kernels,
# find alternative holes surviving a second ordinary moment check.
exec(open('RosaMomentAudit.py').read().split('nodes=')[0])
K=vector([j for j in J if j not in B],1);target=241
L=Counter()
R=[j for j in J if j not in B]
for r in range(len(R)+1):
 if r<=3 or len(R)-r<=3:
  for U in combinations(R,r):L[sum(pow(j,-1,p) for j in U)%p]+=1
pairs=defaultdict(list)
for a in range(166):
 for b in range(a,166):
  s=(a*a+b*b)%p
  v=sum(K[(target+t)%p]+K[(target-t)%p] for t in (a,b))
  pairs[(s,v)].append((a,b))
cnt=local=0; example=None
for (s,v),pos in pairs.items():
 for a,b in pos:
  for c,d in pairs.get((s,v+K[target]),[]):
   cnt+=1
   g=[0]*p;g[0]=1
   for x,sgn in [(a,1),(b,1),(c,-1),(d,-1)]:g[x]+=sgn;g[-x%p]+=sgn
   U=[K[i]+K[(i-a)%p]+K[(i+a)%p]+K[(i-b)%p]+K[(i+b)%p]-K[(i-c)%p]-K[(i+c)%p]-K[(i-d)%p]-K[(i+d)%p] for i in range(p)]
   if all(U[i]>=L[i] for i in range(p)):
    local+=1
    if example is None:example=(a,b,c,d)
print('norm≤9 candidate quadruples preserving second moment and target zero',cnt,'pass target-node lower bounds',local,'sample',example)
# Go beyond one target node: test surviving kernels against all 697
# ordinary count nodes, using independently computed true lower bounds.
survivors=[]
def candidate_vector(K,a,b,c,d):
 return [K[i]+K[(i-a)%p]+K[(i+a)%p]+K[(i-b)%p]+K[(i+b)%p]-K[(i-c)%p]-K[(i+c)%p]-K[(i-d)%p]-K[(i+d)%p] for i in range(p)]
for (s,v),pos in pairs.items():
 for a,b in pos:
  for c,d in pairs.get((s,v+K[target]),[]):
   if all(u>=L[i] for i,u in enumerate(candidate_vector(K,a,b,c,d))):
    survivors.append((a,b,c,d))
nodes=[A for m in (3,2,1,0) for A in combinations(J,m)]
ordered=sorted(nodes,key=lambda A:(len(set(A)-B),-len(A)))
for A in ordered:
 if not survivors: print('all excluded at node',A);break
 R=[j for j in J if j not in A];K2=vector(R,1);L2=Counter()
 for r in range(len(R)+1):
  if r<=3 or len(R)-r<=3:
   for U in combinations(R,r):L2[sum(pow(j,-1,p) for j in U)%p]+=1
 old=len(survivors);survivors=[t for t in survivors if all(u>=L2[i] for i,u in enumerate(candidate_vector(K2,*t)))]
 if len(survivors)!=old:print(A,old,'->',len(survivors),flush=True)
print('surviving full ordinary family',len(survivors),survivors[:5])

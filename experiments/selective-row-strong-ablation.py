exec(open('row-propagation-ablation.py').read().split('for M in (100,300,1000,3000):')[0])
def initial(M,A,rows):
 known={A:1,M:1}
 for p,s,ms in rows:
  z=0;u=(1<<len(s))-1
  for m in ms:z|=m;u&=m
  for j,d in enumerate(s):
   val=1 if u>>j&1 else 0 if not(z>>j&1) else None
   if val is None:continue
   if d in known and known[d]!=val:return False
   known[d]=val
 return not any(v==0 and known.get(d+1)==0 for d,v in known.items())
for M in (100,300,1000,3000):
 for cutoff in (.1,.2,.3):
  tot=0;examples=[]
  for A in range((M+6)//7,(M+2)//3,max(1,M//100)):
   rr=[r for r in getrows(M,A) if r[0]<cutoff*M]
   if initial(M,A,rr) and propagate(M,A,rr)[0]!='survive':tot+=1;examples.append(A)
  print(M,cutoff,tot,examples[:3],flush=True)

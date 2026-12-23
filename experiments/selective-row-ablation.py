exec(open('row-propagation-ablation.py').read().split('for M in (100,300,1000,3000):')[0])
# Choose only medium rows, intentionally excluding large primes that
# dominate the baseline, to test whether long range propagation can add value.
for M in (100,300,1000,3000):
 for cutoff in (.1,.2,.3):
  results=Counter();ex=None
  for A in range((M+6)//7,(M+2)//3,max(1,M//100)):
   rr=[r for r in getrows(M,A) if r[0]<cutoff*M]
   fixed=[r for r in rr if len(r[2])==1]
   f=propagate(M,A,fixed);allr=propagate(M,A,rr)
   results[(f[0]=='survive',allr[0]=='survive')]+=1
   if f[0]=='survive' and allr[0]!='survive':ex=(A,M,allr)
  print(M,cutoff,dict(results),'example',ex,flush=True)

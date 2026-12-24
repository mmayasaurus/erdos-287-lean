from PacketChainControlled import run
from collections import Counter
stats=Counter()
for a in range(500,5001,67):
 for b in range(round(2.3*a),round(3*a),max(1,a//15)):
  old=run(a,b,True,False);new=run(a,b,True,True)
  stats['intervals']+=1
  if old[0]=='pass' and new[0]=='conflict':
   stats['incremental']+=1;print(a,b,new[2],flush=True)
  elif old[0]=='conflict':stats['old']+=1
  else:stats['pass']+=1
print(stats)

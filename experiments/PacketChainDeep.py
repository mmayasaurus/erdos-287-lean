from PacketChainSmall import run
from collections import Counter
stats=Counter();best=(0,None)
for a in range(500,6501,53):
 for b in range(round(2.3*a),round(3*a),max(1,a//15)):
  r=run(a,b)
  if r[0]=='conflict':continue
  ts=r[1];ev={x:(v,c) for x,v,c in ts}
  # Locate a chain initiated by a small-prime unique omission
  memo={}
  def depth(x):
   if x in memo:return memo[x]
   v,c=ev.get(x,(0,('row',0)))
   if c[0]=='unique':ret=(1,[x])
   elif c[0] in ('gap','packet'):
    z,path=depth(c[1]);ret=(z+1,path+[x]) if z else (0,[])
   else:ret=(0,[])
   memo[x]=ret;return ret
  for x,v,c in ts:
   z,path=depth(x)
   if z>best[0]:
    best=(z,(a,b,path));print('BEST',best,flush=True)
  stats['pass']+=1
print(stats,best)

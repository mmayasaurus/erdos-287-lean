"""Meet short unique-pattern families at omitted adjacent prime-power sites."""
import json
from collections import defaultdict
H=json.load(open('UniquePatternsScan.json'))
I=defaultdict(list)
for loss,p,a,b,pat,D,U in H:
 for e in range(2,31):
  h=p**e
  for c in range(a,b+1):
   if c not in pat:I[h*c].append((a*h,(b+1)*h-1,p,e,h,a,b,pat))
res=[]
for d,fs in I.items():
 if d+1 not in I:continue
 for x in fs:
  for y in I[d+1]:
   lo=max(x[0],y[0]);hi=min(x[1],y[1])
   if lo<d and d+1<hi:res.append((d,lo,hi,x[2:],y[2:]))
print('sites',len(I),'adjacent compatible',len(res))
for r in res[:20]:print(r)

from difficult_scan import *
import random
ps=primes(350);rng=random.Random(287430)
hits=[]
for a,b in [(16,62),(23,62),(24,65),(30,84),(61,255),(100,280),(50,170),(80,240),(40,130)]:
 F=forbidden(a,b,ps)
 for m in range(5):
  o=list(range(a,b+1))
  if m==0:o=ordergreedy(a,b,F)
  elif m==1:pass
  elif m==2:o=o[::-1]
  else:rng.shuffle(o)
  try:v=solve(a,b,o,True,10000)
  except Exception:continue
  print(a,b,m,v,flush=True)

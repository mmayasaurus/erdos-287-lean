from math import lcm
from time import perf_counter
p=449
for n in (16,20,30,60,120):
 ds=[p*i for i in range(1,n+1)]
 D=lcm(*ds);m=p
 t=perf_counter();reach={0}
 for d in ds:reach|={(x+D//d)%m for x in reach}
 print(n,2**n,len(reach),round(perf_counter()-t,6))

from sympy import primerange
import random,time,math,json,gmpy2 as g
M=int(json.load(open('w130_reuse_hit.json'))['U']);m=10140;s=1<<m
W=math.lcm(*range(1,410));P=list(primerange(411,15000))
F=[(r,(-pow((W%r)*pow(2,m,r)%r,-1,r))%r) for r in P]
rng=random.Random(287230000);t0=M//(2100*s*W)
Z=[rng.randrange(t0*8//10,t0*11//10) for _ in range(1000)]
a=time.monotonic();old=[]
for z in Z:
 p=g.mpz(W*z*s+1)
 old.append(all(p%r for r in P))
b=time.monotonic();new=[all(z%r!=bad for r,bad in F) for z in Z];c=time.monotonic()
assert old==new
print('candidates',len(Z),'survivors',sum(old),'old seconds',b-a,'new seconds',c-b,'ratio',(b-a)/(c-b),flush=True)

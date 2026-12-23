import random,time
p=1409
for n in (20,100,500,1000):
 random.seed(287+n);w=[random.randrange(p) for _ in range(n)]
 a=1;b=n+1;mask=(1<<(p*b))-1
 t=time.perf_counter()
 for x in w:
  s=x*b;a+=((a<<s)&mask)|(a>>(p*b-s))
 t1=time.perf_counter()-t
 exact=a
 a=1;b=4;mask=(1<<(p*b))-1;low=sum(7<<(b*i) for i in range(p))
 t=time.perf_counter()
 for x in w:
  s=x*b;a=(a+(((a<<s)&mask)|(a>>(p*b-s))))&low
 t2=time.perf_counter()-t
 assert all(((a>>(4*i))&7)==((exact>>((n+1)*i))&7) for i in range(p))
 print(n,'exact',round(t1*1000,3),'ms mod8',round(t2*1000,3),'ms speedup',round(t1/t2,2),'all',p,'digits match')

from collections import Counter
def vp(d,p):
 v=0
 while d%p==0:d//=p;v+=1
 return v
def test(a,b,d2,d3):
 es=[(vp(k,2),vp(k,3)) for k in range(a,b+1)]
 e2=max(x[0] for x in es);e3=max(x[1] for x in es)
 r2=2**min(d2,e2);r3=3**min(d3,e3);mod=r2*r3
 if e2<d2 or e3<d3:return
 w=[pow(2,e2-v2,mod)*pow(3,e3-v3,mod)*pow(k//(2**v2*3**v3),-1,mod)%mod for k,(v2,v3) in zip(range(a,b+1),es)]
 mask=(1<<mod)-1
 def rot(x,w):return ((x<<w)|(x>>(mod-w)))&mask
 x0=0;x1=1<<w[0]
 for v in w[1:-1]:
  x0,x1=x1,rot(x0|x1,v)
 x=rot(x0|x1,w[-1])
 return ((x&1)!=0, x.bit_count(),mod)
for n in (100,1000,10000):
 for d in (2,3,4,5,6):
  c=Counter()
  for b in (n,n+1,round(n*1.3),round(n*1.7)):
   for alpha in (.15,.25,.35):
    r=test(int(b*alpha),b,d,d)
    if r:
     c['tested']+=1;c['zero']+=r[0];c['all']+=r[1]==r[2]
  print(n,d,dict(c),flush=True)

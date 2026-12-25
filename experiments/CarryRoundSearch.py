from math import lcm
from random import Random
from fractions import Fraction
rng=Random(287)
# enumerate all gap-valid paths on small intervals; require endpoints
def paths(a,b):
    if a==b: yield (a,);return
    for k in [a+1,a+2]:
        if k<=b:
            for p in paths(k,b):yield (a,)+p
# Test if mass-range & residue independently compatible, but quotient-remainder
# conditional target outside the convex hull at every feasible carry.
def hull(points):
    P=sorted(set(points))
    def cross(o,a,b): return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
    lo=[];hi=[]
    for p in P:
        while len(lo)>1 and cross(lo[-2],lo[-1],p)<=0:lo.pop()
        lo.append(p)
    for p in reversed(P):
        while len(hi)>1 and cross(hi[-2],hi[-1],p)<=0:hi.pop()
        hi.append(p)
    return lo[:-1]+hi[:-1] if len(P)>1 else P
def separate(H,t):
    # sign of cross product: outside hull gives an exact linear functional
    for a,b in zip(H,H[1:]+H[:1]):
        x,y=b[1]-a[1],a[0]-b[0]
        if x*(t[0]-a[0])+y*(t[1]-a[1])>0:return (x,y)
    return None
for a in range(10,30):
 for b in range(a+2,min(45,a+19)):
    D=lcm(*range(a,b+1))
    W={i:D//i for i in range(a,b+1)}
    P=list(paths(a,b))
    S=[sum(W[i] for i in p) for p in P]
    if not min(S)<D<max(S) or D in S:continue
    for C in list(range(2,min(100,D)))+[d for d in range(100,min(1000,D),11)]:
        Q,R=divmod(D,C)
        v=[(sum(W[i]//C for i in p),sum(W[i]%C for i in p)) for p in P]
        loq,hiq=min(q for q,r in v),max(q for q,r in v)
        lor,hir=min(r for q,r in v),max(r for q,r in v)
        K=[k for k in range(max(0,(lor-R+C-1)//C,Q-hiq),min((hir-R)//C,Q-loq)+1)]
        if len(K)<2 or not any(r%C==R for q,r in v):continue
        H=hull(v)
        cert=[]
        for k in K:
            w=separate(H,(Q-k,R+C*k))
            if w is None:break
            x,y=w
            mx=max(x*q+y*r for q,r in v)
            t=x*(Q-k)+y*(R+C*k)
            if t<=mx:break
            cert.append((k,x,y,mx,t))
        else:
            print('FOUND',a,b,D,C,Q,R,'paths',len(P),'K',K,'cert',cert,'hull',H,flush=True)
            quit()
print('none')

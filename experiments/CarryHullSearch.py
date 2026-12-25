from math import lcm
from itertools import chain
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
    for a,b in zip(H,H[1:]+H[:1]):
        x,y=b[1]-a[1],a[0]-b[0]
        if x*(t[0]-a[0])+y*(t[1]-a[1])>0:return (x,y)
    return None
def get_hull(W,C):
    pair=[[(0,0)],[(0,0)]]
    for w in reversed(W[1:-1]):
        q,r=divmod(w,C)
        take=[(u+q,v+r) for u,v in pair[0]]
        pair=[hull(chain(take,pair[1])),take]
    q1,r1=divmod(W[0],C);q2,r2=divmod(W[-1],C)
    return [(u+q1+q2,v+r1+r2) for u,v in pair[0]]
def has_residue(W,C,D):
    mask=(1<<C)-1
    pair=[1,1]
    for w in reversed(W[1:-1]):
        k=w%C
        take=((pair[0]<<k)|(pair[0]>>(C-k)))&mask
        pair=[take|pair[1],take]
    return (pair[0]>>((D-W[0]-W[-1])%C))&1
for a in range(30,180):
 for b in range(int(2.6*a),int(3.1*a)):
    D=lcm(*range(a,b+1));W=[D//d for d in range(a,b+1)]
    if sum(W)<D:continue
    for C in [7,11,13,17,19,23,29,31,35,49,55,77,91,143,221,323]:
        if not has_residue(W,C,D):continue
        Q,R=divmod(D,C);H=get_hull(W,C)
        loq,hiq=min(q for q,r in H),max(q for q,r in H)
        lor,hir=min(r for q,r in H),max(r for q,r in H)
        K=range(max(0,(lor-R+C-1)//C,Q-hiq),min((hir-R)//C,Q-loq)+1)
        # For easy check verify same functional for all carries zero through sum residues.
        K=range(0,(sum(w%C for w in W)-R)//C+1)
        if len(K)<2:continue
        # optimize one separator at both ends: if both endpoints lie outside same face, every carry excluded
        for x0,y0 in zip(H,H[1:]+H[:1]):
            x,y=y0[1]-x0[1],x0[0]-y0[0]
            mx=max(x*q+y*r for q,r in H)
            t=min(x*(Q-k)+y*(R+C*k) for k in [K.start,K.stop-1])
            if t>mx:
                print('FOUND',a,b,D,C,'K',K.start,K.stop-1,'xy',x,y,'mx',mx,'target',t,flush=True)
                quit()
print('none')

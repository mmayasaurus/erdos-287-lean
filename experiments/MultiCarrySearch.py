from math import lcm,gcd
from fractions import Fraction
from itertools import combinations,product
from functools import reduce
try:
 import numpy as np
 from scipy.spatial import ConvexHull
except ImportError:print('no scipy');quit()
def paths(a,b):
    if a==b:yield (a,);return
    for k in [a+1,a+2]:
        if k<=b:
            for p in paths(k,b):yield (a,)+p
def cross(a,b):return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def slice_interval(P,D):
    res=[]
    for a,b in combinations(P,2):
        if a[0]<=D<=b[0] and a[0]!=b[0]:
            u=Fraction(D-a[0],b[0]-a[0]);res.append((1-u)*a[1]+u*b[1])
        elif b[0]<=D<=a[0] and a[0]!=b[0]:
            u=Fraction(D-b[0],a[0]-b[0]);res.append((1-u)*b[1]+u*a[1])
    if not res:return None
    return min(res),max(res)
for a in range(10,21):
 for b in range(a+2,min(a+21,45)):
    D=lcm(*range(a,b+1));P=list(paths(a,b))
    weights=[[D//d for d in p] for p in P];W=[sum(v) for v in weights]
    if not min(W)<D<max(W) or D in W:continue
    mods=[3,5,7,11,13,17,19,23,29,31,37]
    data={}
    for C in mods:
        R=[sum(x%C for x in v) for v in weights];r=D%C
        if not any(y%C==r for y in R):continue
        # only keep moduli with exact congruence witness and convex hull target at mass D
        points=list(set(zip(W,R)))
        # hull slice via min/max LP over all hull edges (floating exploratory only, later exact)
        try:
            arr=np.asarray([(float(w/D),float(r)) for w,r in points]);h=ConvexHull(arr)
            sl=slice_interval([points[i] for i in h.vertices],D)
        except Exception:continue
        if sl is None:continue
        lo,hi=sl;ks=[k for k in range((max(R)-r)//C+1) if lo<=r+C*k<=hi]
        if not ks:continue
        data[C]=(R,ks)
    for C,E in combinations(data,2):
        if gcd(C,E)>1:continue
        R,ks=data[C];T,ls=data[E]
        if not any(r%C==D%C and t%E==D%E for r,t in zip(R,T)):continue
        p=list(set(zip(W,R,T)))
        try:h=ConvexHull(np.asarray([(float(w/D),float(r),float(t)) for w,r,t in p]))
        except Exception:continue
        facets=[]
        for inds in h.simplices:
            A,B,F=[p[i] for i in inds];v=cross(sub(B,A),sub(F,A));v=tuple(x//reduce(gcd,v) for x in v) if reduce(gcd,v) else v
            for v in [v,tuple(-x for x in v)]:
                m=max(dot(v,z) for z in p)
                facets.append((v,m))
        # test every k and l in range of total remainders, not only projected feasible
        certs=[]
        for k,l in product(range((max(R)-D%C)//C+1),range((max(T)-D%E)//E+1)):
            t=(D,D%C+C*k,D%E+E*l)
            cert=next(((v,m,dot(v,t)) for v,m in facets if dot(v,t)>m),None)
            if cert is None:break
            certs.append((k,l,cert))
        else:
            print('FOUND',a,b,D,C,E,'single carry targets',ks,ls,'certificates',certs,flush=True);quit()
print('none')

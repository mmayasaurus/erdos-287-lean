from math import lcm
from fractions import Fraction
# Efficient exact min/max over prefix and total counts, forced endpoints
def env(a,b,c):
 D=lcm(*range(a,b+1))
 state={(1,1,1):(D//a,D//a)} # last selected, count prefix, total
 for d in range(a+1,b+1):
  w=D//d;new={}
  for (prev,k,l),(lo,hi) in state.items():
   for x in ([1] if d==b or prev==0 else [0,1]):
    key=(x,k+x*(d<=c),l+x);v=(lo+x*w,hi+x*w)
    if key in new:
      old=new[key];new[key]=(min(v[0],old[0]),max(v[1],old[1]))
    else:new[key]=v
  state=new
 return D,{(k,l):v for (prev,k,l),v in state.items()}
def base(D,E):
 F={}
 for (k,l),v in E.items():
  if l in F:F[l]=(min(v[0],F[l][0]),max(v[1],F[l][1]))
  else:F[l]=v
 return any(u<=D<=v for u,v in F.values())
hits=[]
for a in range(10,90):
 for b in range(int(2.65*a),int(2.82*a)+1):
  for c in range(a+1,min(2*a,b),max(1,a//8)):
   D,E=env(a,b,c)
   if base(D,E) and not any(lo<=D<=hi for lo,hi in E.values()):
    left=max(hi for lo,hi in E.values() if hi<D);right=min(lo for lo,hi in E.values() if lo>D)
    print('hit',a,b,c,'bins',len(E),'D',D,'left',left,'right',right,flush=True);hits.append((a,b,c))
    break
  if hits and hits[-1][0]==a:break
 if len(hits)>15:break

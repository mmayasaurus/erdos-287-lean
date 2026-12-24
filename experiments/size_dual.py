from fractions import Fraction as Q
R=[24,120,122,124,126,127,129,166]
F={121,125,128}
def bounds(a,b):
 if b==a+2 and a+1 in F:
  return [(1,Q(1,b),Q(1,b))]
 return [(k,sum((Q(1,min(a+2*i,b-(k-i))) for i in range(1,k+1)),Q()),sum((Q(1,max(a+i,b-2*(k-i))) for i in range(1,k+1)),Q())) for k in range((b-a+1)//2,b-a+1)]
B=[bounds(a,b) for a,b in zip(R,R[1:])]
for T,sgn in [(73,-1),(74,1)]:
 # choose lambda among candidate adjacent differences and maximize lower or minimize upper
 vals={Q(0)}
 ix=1 if sgn==1 else 2
 for row in B:
  vals.update(row[i][ix]-row[i-1][ix] for i in range(1,len(row)))
 def cert(lam):
  f=min if sgn==1 else max
  C=[f(r[ix]-lam*r[0] for r in row) for row in B]
  return Q(1,24)+sum(C)+lam*(T-1),C
 lam=(max if sgn==1 else min)(vals,key=lambda l:cert(l)[0])
 x,C=cert(lam);print(T,sgn,lam,float(x));print(C)

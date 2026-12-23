from fractions import Fraction as F
from math import comb
# f=(1-d)T2*T3+d*y and G=.5+(1/4+5d/4)T4+(1/4-d)T6-d/4
#  T4=8y^4-8y^2+1,T6=32y^6-48y^4+18y^2-1
# symbolic rational polynomial Q=(G-f)/(1-y)
def coeff(d):
 f=[0,3-2*d,0,-10+10*d,0,8-8*d,0]
 g=[F(1,2)-d/4+(F(1,4)+5*d/4)-(F(1,4)-d),0,-8*(F(1,4)+5*d/4)+18*(F(1,4)-d),0,8*(F(1,4)+5*d/4)-48*(F(1,4)-d),0,32*(F(1,4)-d)]
 x=[g[i]-f[i] for i in range(7)]
 q=[];s=0
 for a in x[:-1]:s+=a;q.append(s)
 assert x[-1]==-s
 return q
def cert(d,N):
 a=coeff(d);bmin=F(100)
 for i in range(-N,N):
  p=[sum(a[j]*F(comb(j,r)*i**(j-r),N**j) for j in range(r,6)) for r in range(6)]
  bs=[sum(p[r]*F(comb(k,r),comb(5,r)) for r in range(k+1)) for k in range(6)]
  bmin=min(bmin,min(bs))
 return bmin
# exact certificate testing.
for d in [F(1,64),F(1,32),F(1,16),F(1,12),F(1,10),F(1,8),F(1,6),F(1,5),F(1,4)]:
 v=cert(d,32);print(d,v,'pass',v>=0,flush=True)
lo=F(0);hi=F(1,4)
for _ in range(14):
 d=(lo+hi)/2
 if cert(d,64)>=0:lo=d
 else:hi=d
print('certificate max approx',float(lo),lo,cert(lo,64))

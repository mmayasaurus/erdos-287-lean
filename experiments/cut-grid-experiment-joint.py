from fractions import Fraction
from functools import lru_cache
from math import lcm,gcd,ceil,floor
from itertools import product
# For each window, compare independent mass and cut grids with joint
# grid compatibility for a selected center block of fixed consecutive sites.
def has_point(lo,hi,G):
 return ceil(lo*G)<=floor(hi*G)
def candidates(a,M):
 # select no denominators with a uniquely maximal prime-power in full support.
 # compute fixed point of singleton recurrence.
 S=set(range(a,M+1))
 while True:
  D=lcm(*S) if S else 1
  # all top layers factor-free via prime factors of D
  import sympy as sp
  bad=set()
  for p,e in sp.factorint(D).items():
   q=p**e; row=[n for n in S if n%q==0]
   if len(row)==1:bad.add(row[0])
  if not bad:return sorted(S)
  S-=bad
def hsum(xs):return sum((Fraction(1,d) for d in xs),Fraction(0))
# Prefix and suffix full candidate covers, arbitrary fixed selected local triple.
def scan(a,M):
 S=candidates(a,M)
 if not S or S[0]!=a or S[-1]!=M or any(y-x>2 for x,y in zip(S,S[1:])) or hsum(S)<1:
  return (0,0,0)
 s=set(S); independent=joint=0
 for x in range(a+3,M-7):
  for g,h in product([1,2],repeat=2):
   B=[x,x+g,x+g+h]
   if not all(d in s for d in B):continue
   # no need to rerun fixed-point for this first baseline
   left=[d for d in S if d<x]; right=[d for d in S if d>B[-1]]
   if not left or not right or x-left[-1]>2 or right[0]-B[-1]>2:continue
   P=lcm(*left); R=lcm(*right); G1=gcd(P,lcm(*B,R));G2=gcd(lcm(P,*B),R)
   t=hsum(B);lo=max(Fraction(1,a),1-t-hsum(right));hi=min(hsum(left),1-t-Fraction(1,M))
   if lo>hi or not has_point(lo,hi,G1) or not has_point(lo+t,hi+t,G2):continue
   independent+=1
   # solve z=G1*prefix, z*G2 ≡ -t*G1*G2 modulo G1.
   c=t*G1*G2
   if c.denominator!=1:joint+=1; continue
   gg=gcd(G1,G2); rhs=-int(c)
   if rhs%gg:joint+=1;continue
   mod=G1//gg
   z0=(rhs//gg)*pow(G2//gg,-1,mod)%mod if mod>1 else 0
   # prefix lies at z0/G1 + integer / gg
   shift=Fraction(z0,G1)
   if not has_point(lo-shift,hi-shift,gg):joint+=1
 return (len(S),independent,joint)
if __name__=='__main__':
 from sys import argv
 n=0;ind=0;joint=0;cases=[]
 for M in range(30,201):
  for a in range(max(2,M//8),M//2):
   r=scan(a,M)
   if r[1]:n+=1;ind+=r[1];joint+=r[2]
   if r[2] and len(cases)<5:cases.append((a,M,r))
 print(n,ind,joint,cases)

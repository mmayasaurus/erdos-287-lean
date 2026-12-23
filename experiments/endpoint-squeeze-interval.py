"""For each M calculate compatible starting-denominator interval using
a fixed nonadjacent subset of forced omissions in the upper band.
No exact candidate assumed. Integer harmonic rounding used for bounds."""
from sympy import primerange
from math import log,lcm
from bisect import bisect_left
Q=10**25
for M in (1000,10000,100000,1000000):
 a=8*M//10
 F=sorted(set(primerange(a,9*M//10+1))|{2*p for p in primerange((a+1)//2,9*M//20+1)})
 # remove actual adjacent-zero contradictions to assess boundary-only method
 G=[]
 for n in F:
  if not G or n>G[-1]+1:G.append(n)
 D=sum(Q//y for x,y in zip(G,G[1:]) if (y-x)%2)
 # upper bound uses forced omissions in whole interval, even if consecutive,
 # as their mass still gives a necessary inequality.
 Y=int(.8*log(M));L=1;N=0;B=[0]
 for k in range(1,Y+1):
  H=lcm(L,k);N=N*(H//L)+H//k;L=H;B.append(N)
 bad=set()
 for p in primerange(M//Y+1,M+1):
  k=M//p
  if k<=Y and p>B[k]:bad.update(range(p,M+1,p))
 lower=0;upper=0;raw=0;raw_up=0
 lm=None;um=None;rlo=None;rup=None
 for m in range(M,1,-1):
  if m not in bad:upper+=Q//m+1
  raw_up+=Q//m+1
  if upper>=Q and raw>=0 and um is None:um=m
  if raw_up>=Q and rup is None:rup=m
  # harmonic over m+1..M is prior raw.
  if m<=a and raw+D>2*Q and lm is None:lm=m
  if raw>2*Q and rlo is None:rlo=m
  raw+=Q//m
 print(M,'plain min >',rlo,'plain max <=',rup,'new min >',lm,'new max <=',um,'weighted penalty',D/Q,flush=True)

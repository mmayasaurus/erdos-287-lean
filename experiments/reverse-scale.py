from sympy import isprime, primerange
from math import lcm
import json,sys
pr=list(primerange(2,1000))
templates=json.load(open('rowtemplates.json'))
N=60
best=None;hits=[];memo={}
def find(x,a,M,p):
 for j in range(1,81):
  if x%j:continue
  q=x//j
  if q==p or q<4 or q*q<=M:continue
  l=(a+q-1)//q;h=M//q
  if h-l+1>24 or l<1:continue
  A=lcm(*range(l,h+1));w=sum(A//d for d in range(l,h+1))
  if w>=q:continue
  if q not in memo:memo[q]=all(q%p for p in pr) and isprime(q)
  if memo[q]:return q,j,l,h,A,w
for row in templates:
 p,lo,hi=row['p'],row['lo'],row['hi']
 for e in range(2,N+1):
  H=p**e
  if H*hi<2**64:continue
  a=(lo-1)*H+1;M=(hi+1)*H-1
  for k,l in row['pairs']:
   t=H*k;u=H*l
   for s in (t-1,t+1):
    x=find(s,a,M,p)
    if not x:continue
    for v in (u-1,u+1):
     y=find(v,a,M,p)
     if not y or x[0]==y[0]:continue
     left=min(s,t,u,v);right=max(s,t,u,v)
     if left<a or right>M:continue
     score=(left-a+1)*(M-right+1)
     data=(score,p,e,H,lo,hi,k,l,a,M,left,right,s,t,u,v,x,y)
     hits.append(data)
     if best is None or best[0]<score:best=data
print('probable prime candidate chain count',len(hits),'unique primality screened',len(memo))
print('best',best)
print('top',sorted(hits,reverse=True)[:3])
json.dump(hits,open('reverse-scale-results.json','w'))

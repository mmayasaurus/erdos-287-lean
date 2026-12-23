from sympy import primerange
from math import lcm,log
K=1000
A=1;B=[0]
for k in range(1,K+1):
 A=lcm(A,k);B.append(sum(A//c for c in range(1,k+1)))
for M in (10**3,10**4,10**5,10**6,10**7):
 ps=[int(p) for p in primerange(int(M**.5)+1,M+1) if M//int(p)<=K and B[M//int(p)]<p]
 c=sum(M//p-(M//2-1)//p for p in ps)
 print(M,len(ps),c,c/(M*log(log(M))/log(M)))

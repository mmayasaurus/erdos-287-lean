from pathlib import Path
from math import lcm
C=[0];L=1;A=0
for k in range(1,16001):
 n=lcm(L,k);A=A*(n//L)+n//k;L=n;C.append(A)
covered=277;old=16*1488559**182-1;N=2**10835;seam=0
for i,line in enumerate(Path('/tmp/oma_certificate.txt').read_text().splitlines(),1):
 f=line.split()
 if f[0]=='E':
  h,t,m,c,b,u,v=map(int,f[1:]);assert t%b==0
  P=(t<<m)+1;Q=((t//b*c)<<m)+1;end=(2<<h)-1
 else:
  t,m,u,v=map(int,f);P=t if m==0 else (t<<m)+1;Q=2*P-1;c,b=2,1;end=27*min(c*P,b*Q)//10
 x,y=sorted([c*P,b*Q]);assert y==x+1 and y<=covered+1 and covered<end and 10*end<=27*x
 if i==10309:
  assert end==N-1;end=1059*N//1000;assert 1000*end<=2718*x
 for p in [P,Q]:
  k=end//p;assert 1<=k<len(C) and C[k]<p
 if seam==0 and end>old:seam=i
 covered=end
print('Independent exact integer interval and both cofactor budget checks passed for',i,'rows; seam',seam,'terminal',covered.bit_length(),'bits')

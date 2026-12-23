from math import lcm,log
S=sorted({2**i*3**j for i in range(10) for j in range(10) if 2**i*3**j<=192})
D=lcm(*S);b=1;n=0;sv=0
for s,t in zip(S,S[1:]):
 b|=b<<(D//s);n+=1;f=b.bit_count()
 sv+=(1/s-1/t)*log(2**n/f)/3
 print(s,t,n,f)
print('entropy',log(2)-sv,'threshold',1/(log(2)-sv))

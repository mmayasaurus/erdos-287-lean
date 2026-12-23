"""Reuse already certified Proth primes from the terminal rows; only
one fresh prime needs checking. Keep exact old LCM budget for both."""
import gmpy2 as g,math,json
M=105922*2**10835//100000
D=1;Dsum=[0]
for k in range(1,10001):
    D=math.lcm(D,k)
    # exact cleared coefficient sum via recurrence
    if k==1:S=1
    else:S=S*(D//old)+D//k
    old=D;Dsum.append(S)
import bisect
P={}
for i,line in enumerate(open('/tmp/oma_certificate.txt'),1):
    if i<10302:continue
    _,h,t,m,c,b,u,v=line.split();h,t,m,c,b,u,v=map(int,(h,t,m,c,b,u,v))
    P[(t,m)]=u;P[(t//b*c,m)]=v
count=0
new=0
best=None
for (t,m),w in P.items():
    p=(t<<m)+1;K=bisect.bisect_left(Dsum,p)-1
    # n chosen to maximize U, bound both prime cofactors < K+1.
    vlo=(M*5000//13590)//p
    vhi=min(K*5000//13590+1,M//p)
    for a in range(max(1,vlo),vhi+1):
        for b in (a-1,a+1):
            if b<=0 or t*a%b:continue
            tq=t*a//b;q=(tq<<m)+1
            n=min(a*p,b*q)
            if abs(a*p-b*q)!=1 or n>M:continue
            U=min(13590*(n//5000),(K+1)*p-1)
            l=bisect.bisect_left(Dsum,q)-1
            U=min(U,(l+1)*q-1)
            if U<=M:continue
            count+=1
            if (tq,m) in P:continue
            new+=1
            if not g.is_prime(q,10):continue
            for v in range(2,10000):
                if g.powmod(v,(q-1)//2,q)==q-1:
                    print('HIT',i,'a',a,'b',b,'factor',float(U/M),flush=True)
                    json.dump(dict(t=t,m=m,a=a,b=b,w=w,v=v,tq=tq,U=str(U),n=str(n),k=U//p,l=U//q),open('reuse_oma_hit.json','w'));raise SystemExit
                    break
print('tested',count,'new',new)

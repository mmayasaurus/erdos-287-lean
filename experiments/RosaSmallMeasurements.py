exec(open('RosaCountAudit.py').read().split('audit(331')[0])
p=1409;J=list(range(1,19));B={13,17}
def coef(A,x):
 K=dp(p,[j for j in J if j not in A]);return sum(((K[(x-i)%p]+K[(x+i)%p])%2)<<(i-1) for i in range(1,(p+1)//2))
t=coef(B,121)
basis={}
def reduce(v):
 while v:
  k=v.bit_length()
  if k not in basis:break
  v^=basis[k]
 return v
# All zero measurements of depth <=2, never including the target pair.
for d in range(4):
 for A in combinations(J,d):
  if B<=set(A):continue
  v=reduce(coef(A,0))
  if v:basis[v.bit_length()]=v
 print('depth',d,'rank',len(basis),'target in span',reduce(t)==0)

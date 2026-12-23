"""Generate checked local recurrence tables. No assumption of search correctness."""
from math import lcm
import sys
p,k=map(int,sys.argv[1:3])
D=lcm(*range(1,k+1))
T={(0,0):(0,0)}
def serialize(T,sz):
 return '['+','.join('['+','.join('some ('+str(T[r,s][0])+','+str(T[r,s][1])+')' if (r,s) in T else 'none' for s in range(sz+1))+']' for r in range(p))+']'
name=f'MassStaged{p}_{k}'
with open(name+'.lean','w') as f:
 f.write('module\npublic import MassDPStaged\n@[expose] public section\nnamespace Erdos287\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n')
 ws=[]
 f.write(f'def m{p}T0 : List (List (Option (Nat×Nat))) := '+serialize(T,0)+'\n')
 f.write(f'theorem m{p}E0 : listMass {p} []=m{p}T0 := by decide +kernel\n')
 for i,j in enumerate(range(k,0,-1),1):
  w=D//j; B=T.copy()
  for (r,s),(l,u) in T.items():
   t=((r+w)%p,s+1);a,b=B.get(t,(l+w,u+w));B[t]=(min(a,l+w),max(b,u+w))
  T=B; ws.insert(0,w)
  f.write(f'def m{p}T{i} : List (List (Option (Nat×Nat))) := '+serialize(T,i)+'\n')
  f.write(f'theorem m{p}E{i} : listMass {p} {ws}=m{p}T{i} := by\n  rw [listMass_cons, m{p}E{i-1}]\n  decide +kernel\n')
 f.write(f'#print axioms m{p}E{k}\nend Erdos287\n')

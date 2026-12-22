from pathlib import Path
from math import lcm
z=Path('/tmp/oma_certificate.txt').read_text().splitlines()
import sys
start=int(sys.argv[1])
N=int(sys.argv[2])
s='''module
public import OMAProth
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
'''
rows=[]
for i in range(start,start+N):
 f=z[i-1].split();h,t,m,c,b,u,v=map(int,f[1:]);P=(t<<m)+1;Q=((t//b*c)<<m)+1;U=(2<<h)-1
 rows.append((P,Q,U))
K=max(U//min(P,Q) for P,Q,U in rows)
minprime=min(min(P,Q) for P,Q,U in rows)
s+=f"""private theorem omaBudget{start} :
    ((List.range' 1 {K}).map (fun c => listLCM (List.range' 1 {K})/c)).sum < {minprime} := by decide +kernel
"""
for i in range(start,start+N):
 f=z[i-1].split();h,t,m,c,b,u,v=map(int,f[1:]);P=(t<<m)+1;Q=((t//b*c)<<m)+1;U=(2<<h)-1
 x,y=sorted([c*P,b*Q])
 if c*P>x:P,Q=Q,P;u,v=v,u;c,b=b,c
 k,l=K,K
 assert y==x+1 and U<=1358*(x//500)
 s+=f'''
def omaP{i} : Nat := {P}
def omaQ{i} : Nat := {Q}
def omaN{i} : Nat := {x}
def omaU{i} : Nat := 2^{h+1}-1
private theorem omaPrimeP{i} : IsPrimeNat omaP{i} :=
  oma_proth omaP{i} {m-1} {u} {P.bit_length()} (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem omaPrimeQ{i} : IsPrimeNat omaQ{i} :=
  oma_proth omaQ{i} {m-1} {v} {Q.bit_length()} (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem omaWindow{i} : intervalExcluded (omaN{i}+1) omaU{i} :=
  oma_adjacent_window omaP{i} omaQ{i} omaN{i} omaU{i} {k} {l}
    omaPrimeP{i}.1 omaPrimeQ{i}.1 omaPrimeP{i}.2 omaPrimeQ{i}.2
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (Nat.lt_of_lt_of_le omaBudget{start} (by decide +kernel)) (Nat.lt_of_lt_of_le omaBudget{start} (by decide +kernel)) (by decide +kernel) (by decide +kernel)
'''
 if i==start:s+=f'''theorem omaSeam : omaN{i}+1 ≤ 16*1488559^182 := by decide +kernel
theorem omaJoined{i} (h : intervalExcluded 2 (16*1488559^182-1)) : intervalExcluded 2 omaU{i} :=
  intervalExcluded_join _ _ _ _ h omaWindow{i} (by decide +kernel)
'''
 else:s+=f'''
theorem omaJoined{i} (h : intervalExcluded 2 (16*1488559^182-1)) : intervalExcluded 2 omaU{i} :=
  intervalExcluded_join _ _ _ _ (omaJoined{i-1} h) omaWindow{i} (by decide +kernel)
'''
s+='#print axioms omaJoined'+str(start+N-1)+'\nend Erdos287\n'
Path(f'OMABatch{start}.lean').write_text(s)
print(start,start+N-1,len(s))

from math import lcm
import sys
p,lo,hi=map(int,sys.argv[1:4]);req=set(map(int,sys.argv[4:]));D=lcm(*range(lo,hi+1));name=f'CompactList{p}_{lo}_{hi}'+('_f'+'_'.join(map(str,sorted(req))) if req else '')
def serialize(T):return '['+','.join('some '+str(T[r]) if r in T else 'none' for r in range(p))+']'
T={0:0};ws=[]
with open(name+'.lean','w') as f:
 f.write('module\npublic import CompactListStep\n@[expose] public section\nnamespace Erdos287\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n')
 f.write(f'def {name}T0 : List (Option Nat) := {serialize(T)}\ntheorem {name}E0 : compactList {p} []={name}T0 := by decide +kernel\n')
 for i,j in enumerate(range(hi,lo-1,-1),1):
  w=D//j;force=j in req;B={} if force else T.copy()
  for r,v in T.items():
   t=(r+w)%p;B[t]=max(B.get(t,-1),v+w)
  T=B;pre='['+', '.join(f'({w},{str(flag).lower()})' for w,flag in ws)+']';ws.insert(0,(w,force));s='['+', '.join(f'({w},{str(flag).lower()})' for w,flag in ws)+']'
  f.write(f'def {name}T{i} : List (Option Nat) := {serialize(T)}\ntheorem {name}E{i} : compactList {p} {s}={name}T{i} := by\n  rw [show compactList {p} {s}=compactListStep {p} {w} {str(force).lower()} (compactList {p} {pre}) from rfl,{name}E{i-1}]\n  decide +kernel\n')
 f.write(f'#print axioms {name}E{hi-lo+1}\nend Erdos287\n')

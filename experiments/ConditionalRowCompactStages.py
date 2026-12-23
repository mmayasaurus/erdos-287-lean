"""Generate independent local maximum tables, with exact kernel replay."""
from pathlib import Path
from math import lcm
import sys
p,lo,hi=map(int,sys.argv[1:4]); req=set(map(int,sys.argv[4:]))
D=lcm(*range(lo,hi+1));name=f'Compact{p}_{lo}_{hi}' + ('_f'+'_'.join(map(str,sorted(req))) if req else '')
def serialize(T):return '['+','.join('some '+str(T[r]) if r in T else 'none' for r in range(p))+']'
T={0:0};ws=[]
f=open(name+'.lean','w');f.write('module\npublic import ConditionalRowCompact\npublic import Mathlib.Tactic.IntervalCases\n@[expose] public section\nnamespace Erdos287\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n')
f.write('def '+name+'Table (xs : List (Option Nat)) : CompactMass := fun r=>xs[r]?.getD none\n')
f.write(f'def {name}T0 := {serialize(T)}\ntheorem {name}E0 : compactMass {p} []={name}Table {name}T0 := by\n  funext r\n  by_cases h : r<{p}\n  · interval_cases r <;> decide +kernel\n  · have hn : {name}T0[r]?=none := List.getElem?_eq_none (by simp [{name}T0]; omega)\n    simp [compactMass,{name}Table,hn]; omega\n')
for i,j in enumerate(range(hi,lo-1,-1),1):
 w=D//j;forced=j in req;B={} if forced else T.copy()
 for r,v in T.items():
  t=(r+w)%p;B[t]=max(B.get(t,-1),v+w)
 T=B;ws.insert(0,(w,forced))
 s='['+', '.join(f'({w},{str(flag).lower()})' for w,flag in ws)+']'
 f.write(f'def {name}T{i} := {serialize(T)}\n')
 f.write(f'theorem {name}E{i} : compactMass {p} {s}={name}Table {name}T{i} := by\n  rw [show compactMass {p} {s}=compactStep {p} {w} {str(forced).lower()} (compactMass {p} {"["+s[s.index(", (")+2:] if i>1 else "[]"}) from rfl,{name}E{i-1}]\n  funext r\n  by_cases h : r<{p}\n  · interval_cases r <;> decide +kernel\n  · have hn : {name}T{i}[r]?=none := List.getElem?_eq_none (by simp [{name}T{i}]; omega)\n    simp [compactStep,{name}Table,hn,h]\n')
f.write(f'#print axioms {name}E{hi-lo+1}\nend Erdos287\n')

"""Produce exact integer row and pair certificates and aggregate wrappers."""
from PairMassSearch import row
from itertools import product
from math import isqrt,lcm
from sympy import primerange
import sys
a,b,p,q,d,e=map(int,sys.argv[1:]);name=f'JointMass{a}_{b}'
R={p:r for p in primerange(isqrt(b)+1,b+1) if(r:=row(a,b,p))}
D=lcm(*range(a,b+1)); P=sorted(R);others=[r for r in P if r not in (p,q)]
groups=[list(R[r][0]) for r in others]+[list(R[p][0])+list(R[q][0])]
free=[x for x in range(a,b+1) if all(x%r for r in P)]
def upper(r):return int(R[r][2]*D)
U=int(max(x+y for A,x in R[p][1] for B,y in R[q][1] if d not in A or e not in B)*D)
F=sum(D//x for x in free);assert F+U+sum(upper(r) for r in others)<D
def expr(names,cs):return '+'.join(f'(if {x} then {c} else 0)' for x,c in zip(names,cs))
with open(name+'.lean','w') as f:
 f.write('module\npublic import JointMass92Actual\n@[expose] public section\nnamespace Erdos287\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n')
 def cert(r,ds,lim):
  A=lcm(*(x//r for x in ds));names=[f'x{i}' for i in range(len(ds))]
  f.write(f'theorem {name}_row{r} : ∀ '+' '.join(names)+f' : Bool, {r} ∣ ({expr(names,[A//(x//r) for x in ds])} : Nat) → ({expr(names,[D//x for x in ds])} : Nat)≤{lim} := by decide +kernel\n')
 for r in others:cert(r,R[r][0],upper(r))
 ds=groups[-1];names=[f'x{i}' for i in range(len(ds))]
 A=lcm(*(x//p for x in R[p][0]));B=lcm(*(x//q for x in R[q][0]))
 f.write(f'theorem {name}_pair : ∀ '+' '.join(names)+f' : Bool, {p} ∣ ({expr(names,[A//(x//p) if x%p==0 else 0 for x in ds])} : Nat) → {q} ∣ ({expr(names,[B//(x//q) if x%q==0 else 0 for x in ds])} : Nat) → ({names[ds.index(d)]}=true ∨ {names[ds.index(e)]}=true) → ({expr(names,[D//x for x in ds])} : Nat)≤{U} := by decide +kernel\n')
 f.write(f'def {name}D : Nat := {D}\ndef {name}Free : List Nat := {free}\ntheorem {name}_bound (b : Nat→Bool)\n')
 for r in P:
  ds=R[r][0];A=lcm(*(x//r for x in ds));f.write(f'    (h{r} : {r} ∣ ({expr([f"b {x}" for x in ds],[A//(x//r) for x in ds])} : Nat))\n')
 f.write(f'    (hg : b {d}=true ∨ b {e}=true) : ((List.range\' {a} {b-a+1}).map (fun d=>if b d then {name}D/d else 0)).sum < {name}D := by\n')
 for r in others:f.write(f'  have h{r}b := {name}_row{r} '+' '.join(f'(b {x})' for x in R[r][0])+f' h{r}\n')
 f.write(f'  have hp := {name}_pair '+' '.join(f'(b {x})' for x in groups[-1])+f' (by simpa using h{p}) (by simpa using h{q}) hg\n')
 f.write(f'  have hf := bounded_bool_sum b (fun d=>{name}D/d) {name}Free\n  have hfree : ({name}Free.map (fun d=>{name}D/d)).sum = {F} := by decide +kernel\n  rw [hfree] at hf\n')
 f.write(f'  have hperm : (List.range\' {a} {b-a+1}).Perm ({name}Free ++ '+' ++ '.join(map(str,groups))+') := by decide +kernel\n')
 f.write(f'  rw [(hperm.map (fun d=>if b d then {name}D/d else 0)).sum_eq]\n  simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,{name}D] at *\n  norm_num at *\n  omega\n#print axioms {name}_bound\nend Erdos287\n')

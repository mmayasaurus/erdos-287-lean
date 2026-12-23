from itertools import product
from math import lcm
a,b=92,264;ps=[17,19,23,29,37,47];D=lcm(*range(a,b+1));rows={p:[x for x in range(a,b+1) if x%p==0] for p in ps};opts={}
for p,ds in rows.items():
 L=lcm(*(d//p for d in ds));opts[p]=[(bits,sum(D//d*bit for d,bit in zip(ds,bits))) for bits in product([0,1],repeat=len(ds)) if sum(L//(d//p)*bit for d,bit in zip(ds,bits))%p==0]
V={p:max(v for _,v in o) for p,o in opts.items()};V['pair']=max(v+w for (s,v),(t,w) in product(opts[19],opts[47]) if s[0] or t[0])
groups=[rows[p] for p in [17,23,29,37]]+[rows[19]+rows[47]];free=[x for x in range(a,b+1) if not any(x%p==0 for p in ps)]
def L(xs):return str(xs)
def expr(ds,cs):return '+'.join(f'(if b {d} then {c} else 0)' for d,c in zip(ds,cs))
with open('JointMass92Actual.lean','w') as f:
 f.write('module\npublic import JointMass92\npublic import RowPropagationActual\npublic import SplitDenominators\n@[expose] public section\nnamespace Erdos287\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n')
 f.write('theorem bounded_bool_sum (b : Nat→Bool) (w : Nat→Nat) (xs : List Nat) : (xs.map (fun d=>if b d then w d else 0)).sum≤(xs.map w).sum := by\n  induction xs with\n  | nil => simp\n  | cons x xs ih => cases h : b x <;> simp [h] <;> omega\n')
 f.write(f'def massD92 : Nat := {D}\ndef massFree92 : List Nat := {L(free)}\n')
 f.write('theorem joint_mass92_bound (b : Nat→Bool)\n')
 for p,ds in rows.items():
  A=lcm(*(d//p for d in ds)); f.write(f'    (h{p} : {p} ∣ ({expr(ds,[A//(d//p) for d in ds])} : Nat))\n')
 f.write('    (hg : b 94=true ∨ b 95=true) :\n    ((List.range\' 92 173).map (fun d=>if b d then massD92/d else 0)).sum < massD92 := by\n')
 for p in [17,23,29,37]:
  f.write(f'  have h{p}b := mass92_row{p} '+ ' '.join(f'(b {d})' for d in rows[p])+f' h{p}\n')
 f.write('  have hpair := mass92_pair '+' '.join(f'(b {d})' for d in groups[-1])+' h19 h47 (hg.symm)\n')
 f.write('  have hf := bounded_bool_sum b (fun d=>massD92/d) massFree92\n')
 f.write('  have hfree : (massFree92.map (fun d=>massD92/d)).sum = '+str(sum(D//d for d in free))+' := by decide +kernel\n')
 f.write('  rw [hfree] at hf\n')
 # use permutation + sum append to partition; simp then omega
 f.write(f'  have hp : (List.range\' 92 173).Perm (massFree92 ++ '+ ' ++ '.join(L(g) for g in groups)+') := by decide +kernel\n')
 f.write('  rw [(hp.map (fun d=>if b d then massD92/d else 0)).sum_eq]\n')
 f.write('  simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,massD92] at *\n')
 f.write('  omega\n#print axioms joint_mass92_bound\nend Erdos287\n')

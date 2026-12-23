"""Generate exact aggregate proof using staged list-DP certificates.
Assumes all nontrivial row tables and forced pair tables have been checked."""
from math import lcm,isqrt
from ConditionalRowPairSearch import getrow
from ConditionalRowDP import cond
from sympy import primerange
import sys
a,b,pforced,pabsent,edge=map(int,sys.argv[1:]);R={p:r for p in primerange(isqrt(b)+1,b+1) if(r:=getrow(p,a,b))};P=list(R)
D=lcm(*range(a,b+1));N=b-a+1;name=f'CompactActual{a}_{b}'
j=edge//pforced if edge%pforced==0 else (edge+1)//pforced
k=edge//pabsent if edge%pabsent==0 else (edge+1)//pabsent
assert abs(pforced*j-pabsent*k)==1
def nm(p,js,forced=None):return f'CompactList{p}_{js[0]}_{js[-1]}'+('' if forced is None else f'_f{forced}')
mods=[nm(p,js) for p,(js,_) in R.items()]+[nm(pforced,R[pforced][0],j),nm(pabsent,R[pabsent][0],k)]
f=open(name+'.lean','w')
f.write('module\npublic import CompactListRowBound\npublic import JointMass92Actual\n'+''.join('public import '+m+'\n' for m in mods)+'@[expose] public section\nnamespace Erdos287\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n')
for p,(js,U) in R.items():
 A,u=cond(p,js);m=nm(p,js)
 f.write(f'theorem {name}_row{p} (ks : List Nat) (h : ks.Sublist {list(js)}) (hm : (ks.map (fun c=>{A}/c)).sum%{p}=0) : (ks.map (fun c=>{A}/c)).sum≤{u} := by\n')
 f.write(f'  apply compact_list_unforced_bound {p} (by decide) ks {list(js)} (fun c=>{A}/c) h {u} hm\n  change (compactList {p} ['+', '.join(f'({A//c},false)' for c in js)+f'])[0]?.getD none=some {u}\n  rw [{m}E{len(js)}]\n  decide +kernel\n')
f.write(f'theorem {name}_actual (xs : List Nat) (hs : xs.Sublist (List.range\' {a} {N}))\n    (hpos : ∀ d∈xs,0<d) (hg : {edge}∈xs ∨ {edge+1}∈xs) : numer xs≠denom xs := by\n  intro he\n')
f.write('  have rowMem (q c : Nat) (hq : 0<q) : c∈((xs.filter (fun d=>decide (q∣d))).map (fun d=>d/q)) ↔ q*c∈xs := by\n    constructor\n    · intro hm\n      obtain ⟨d,hd,heq⟩ := List.mem_map.mp hm\n      obtain ⟨hm,hdiv⟩ := List.mem_filter.mp hd\n      have hh : q∣d := of_decide_eq_true hdiv\n      have hprod := Nat.div_mul_cancel hh\n      rw [heq,Nat.mul_comm] at hprod\n      exact hprod ▸ hm\n    · intro hm\n      refine List.mem_map.mpr ⟨q*c, List.mem_filter.mpr ⟨hm,decide_eq_true (dvd_mul_right q c)⟩,?_⟩\n      exact Nat.mul_div_cancel_left c hq\n')
for q,(js,U) in R.items():
 A,u=cond(q,js)
 f.write(f'  let ks{q} := (xs.filter (fun d=>decide ({q}∣d))).map (fun d=>d/{q})\n  have sub{q} : ks{q}.Sublist {list(js)} := by\n    have hh := (hs.filter (fun d=>decide ({q}∣d))).map (fun d=>d/{q})\n    rw [show ((List.range\' {a} {N}).filter (fun d=>decide ({q}∣d))).map (fun d=>d/{q})={list(js)} by decide +kernel] at hh\n    exact hh\n')
 f.write(f'  have p{q} : ∀ r : Nat,r∣{q} → 1<r → r<{q} → False := by\n    intro r hr h1 hlt\n    have hp : Nat.Prime {q} := by decide\n    have hh := (Nat.dvd_prime hp).mp hr\n    omega\n')
 f.write(f'  have hh{q} := top_layer_congruence {q} 0 {A} xs (by decide) p{q} hpos he (by\n    intro d hm hd\n    have hh : d/{q}∈ks{q} := by apply List.mem_map.mpr; exact ⟨d,List.mem_filter.mpr ⟨hm,by simpa using hd⟩,rfl⟩\n    exact (show ∀ c∈{list(js)},c∣{A} by decide +kernel) _ (sub{q}.subset hh))\n  have hm{q} : (ks{q}.map (fun c=>{A}/c)).sum%{q}=0 := Nat.mod_eq_zero_of_dvd (by simpa [ks{q},Function.comp_def] using hh{q})\n  have hb{q} := {name}_row{q} ks{q} sub{q} hm{q}\n')
q=pabsent;js=R[q][0];A,m=cond(q,js,[k]);assert m<0
f.write(f'  have habs : {q*k}∉xs := by\n    intro h\n    have hj : {k}∈ks{q} := (rowMem {q} {k} (by decide)).mpr (by simpa using h)\n    apply compact_list_forced_impossible {q} (by decide) ks{q} {list(js)} (fun c=>{A}/c) {k} sub{q} hj (by decide) hm{q}\n    change (compactList {q} ['+', '.join(f'({A//c},{str(c==k).lower()})' for c in js)+f'])[0]?.getD none=none\n    rw [{nm(q,js,k)}E{len(js)}]\n    decide +kernel\n')
q=pforced;js=R[q][0];A,m=cond(q,js,[j]);assert m>=0
f.write(f'  have hin : {q*j}∈xs := hg.'+('resolve_right' if q*j==edge else 'resolve_left')+' habs\n')
f.write(f'  have hf : (ks{q}.map (fun c=>{A}/c)).sum≤{m} := by\n    have hj : {j}∈ks{q} := (rowMem {q} {j} (by decide)).mpr (by simpa using hin)\n    apply compact_list_forced_bound {q} (by decide) ks{q} {list(js)} (fun c=>{A}/c) {j} {m} sub{q} hj (by decide) hm{q}\n    change (compactList {q} ['+', '.join(f'({A//c},{str(c==j).lower()})' for c in js)+f'])[0]?.getD none=some {m}\n    rw [{nm(q,js,j)}E{len(js)}]\n    decide +kernel\n')
f.write(f'  let D : Nat := {D}\n');free=[x for x in range(a,b+1) if all(x%q for q in P)]
f.write(f'  let free : List Nat := {free}\n  let bit : Nat→Bool := fun n=>decide (n∈xs)\n  let w : Nat→Nat := fun d=>D/d\n  have hfree := bounded_bool_sum bit w free\n  have hfv : (free.map w).sum={sum(D//x for x in free)} := by decide +kernel\n  rw [hfv] at hfree\n')
for q,(js,U) in R.items():
 A,u=cond(q,js);ds=[q*c for c in js];val=m if q==pforced else u;scale=D//(q*A);assert D==scale*q*A
 f.write(f'  have hrow{q} : (({ds} : List Nat).map (fun d=>if bit d then w d else 0)).sum≤{scale*val} := by\n    have hh := mem_weight_sum_eq ks{q} {list(js)} (fun c=>{A}/c) ((by decide : ({list(js)} : List Nat).Nodup).sublist sub{q}) sub{q} (by decide)\n    have hb := '+('hf' if q==pforced else f'hb{q}')+f'\n    rw [hh] at hb\n    have hmul := Nat.mul_le_mul_left {scale} hb\n    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.mul_add,mul_ite,Nat.mul_zero] at hmul\n    simp only [ks{q},rowMem {q} _ (by decide)] at hmul\n    norm_num at hmul\n    simpa [bit,w,D,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc] using hmul\n')
f.write(f'  have hp : (List.range\' {a} {N}).Perm (free ++ '+' ++ '.join(str([q*c for c in R[q][0]]) for q in P)+') := by decide +kernel\n')
f.write(f'  have hslt : ((List.range\' {a} {N}).map (fun d=>if bit d then w d else 0)).sum<D := by\n    rw [(hp.map (fun d=>if bit d then w d else 0)).sum_eq]\n    simp only [List.map_append,List.sum_append]\n    dsimp [D] at *\n    omega\n')
# same final argument from 292
s=open('Compact292Aggregate.lean').read();tail=s[s.index("  have hn : (List.range' 292 552).Nodup"):]
f.write(tail.replace("List.range' 292 552",f"List.range' {a} {N}").replace('compact292_actual',name+'_actual'))

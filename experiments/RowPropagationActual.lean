module
public import RowPatternArithmetic
public import CofactorResidue
@[expose] public section
namespace Erdos287
/-- Clearing modular weights by membership in a finite reference row
is equivalent to summing the selected sublist. -/
theorem mem_weight_sum_eq (xs : List Nat) (cs : List Nat) (w : Nat→Nat)
    (hn : xs.Nodup) (hsub : xs.Sublist cs) (hc : cs.Nodup) :
    (xs.map w).sum = (cs.map (fun d => if d∈xs then w d else 0)).sum := by
  induction hsub with
  | slnil => simp
  | @cons l r a h ih =>
    have hnot : a∉l := fun hm => (List.nodup_cons.mp hc).1 (h.subset hm)
    simp only [List.map_cons,List.sum_cons]
    rw [if_neg hnot, Nat.zero_add]
    exact ih hn (List.nodup_cons.mp hc).2
  | @cons_cons l r a h ih =>
    have hcn := (List.nodup_cons.mp hc).1
    simp only [List.map_cons,List.sum_cons, List.mem_cons, true_or, if_pos]
    congr 1
    rw [ih (List.nodup_cons.mp hn).2 (List.nodup_cons.mp hc).2]
    apply congrArg List.sum
    apply List.map_congr_left
    intro d hd
    have hne : d≠a := fun e => hcn (e ▸ hd)
    simp [hne]

#print axioms mem_weight_sum_eq
end Erdos287

module
public import BudgetResidueDP
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def budgetStep (m D P B z : Nat) (T : Array (Array Nat)) : Array (Array Nat) :=
  Array.ofFn (fun (p : Fin (P+1))=>Array.ofFn (fun (b : Fin (B+1))=>
      ([p.val+1,p.val+2].filter (fun x=>x≤z ∧ z-x≤b.val)).foldl
        (fun acc x=>acc ||| rotateResidues m (D/x) ((T[x]?).getD #[])[b.val-(z-x)]!) 0))

theorem budgetTable_cons (m D e P B z : Nat) (zs : List Nat) :
    budgetTable m D e P B (z::zs)=budgetStep m D P B z (budgetTable m D e P B zs) := rfl
theorem budgetTable_append (m D e P B : Nat) (as bs : List Nat) :
    budgetTable m D e P B (as++bs) = as.foldr (budgetStep m D P B) (budgetTable m D e P B bs) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append,List.foldr_cons,budgetTable_cons,ih]

#print axioms budgetTable_append
end Erdos287

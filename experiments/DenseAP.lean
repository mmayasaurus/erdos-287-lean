module
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Basic
@[expose] public section
namespace Erdos287
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-- Every nine-site word with no adjacent holes contains a retained
three-term arithmetic progression of step at most three. -/
theorem dense_nine_AP :
    ∀ S : Finset (Fin 9),
    (∀ i : Fin 8, (⟨i.val, by omega⟩ : Fin 9) ∈ S ∨ (⟨i.val+1, by omega⟩ : Fin 9) ∈ S) →
    ∃ a b c : Fin 9, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a.val < b.val ∧ b.val-a.val=c.val-b.val ∧ b.val<c.val ∧ b.val-a.val≤3 := by
  decide +kernel

#print axioms dense_nine_AP
end Erdos287

import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- A contact can be rejected by an exceptional label at either end.
If the number of contacts exceeds the exception incidence budget,
at least one contact has two nonexceptional labels. -/
theorem exceptional_contact_count {I J:Type*} [DecidableEq I] [DecidableEq J]
    (C:Finset I) (E:Finset J) (l r:I→J) (K:ℕ)
    (hl:∀ j∈E,(C.filter (fun i=>l i=j)).card≤K)
    (hr:∀ j∈E,(C.filter (fun i=>r i=j)).card≤K)
    (hlarge:2*K*E.card<C.card) :
    ∃ i∈C,l i∉E ∧ r i∉E := by
  classical
  by_contra! h
  let L := E.biUnion (fun j=>C.filter (fun i=>l i=j))
  let R := E.biUnion (fun j=>C.filter (fun i=>r i=j))
  have hsub:C⊆L∪R := by
    intro i hi
    by_cases h1:l i∈E
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨l i,h1,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩)
    · have h2 := h i hi h1
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r i,h2,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩)
  have hL:L.card≤E.card*K := by
    calc
      _ ≤ ∑ j∈E,(C.filter (fun i=>l i=j)).card := Finset.card_biUnion_le
      _ ≤ ∑ j∈E,K := Finset.sum_le_sum hl
      _ = _ := by simp
  have hR:R.card≤E.card*K := by
    calc
      _ ≤ ∑ j∈E,(C.filter (fun i=>r i=j)).card := Finset.card_biUnion_le
      _ ≤ ∑ j∈E,K := Finset.sum_le_sum hr
      _ = _ := by simp
  have hh := (Finset.card_le_card hsub).trans (Finset.card_union_le L R)
  nlinarith
#print axioms exceptional_contact_count
end Erdos287

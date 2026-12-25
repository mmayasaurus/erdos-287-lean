import Mathlib.Tactic
open scoped BigOperators
namespace LocalCRTIncidences
/-- If each witness is counted at most B times, a large incidence
family provides many distinct witnesses. -/
theorem incidence_lower_bound {X P : Type*} [DecidableEq X] [DecidableEq P]
    (S : Finset (X×P)) (B : ℕ)
    (h : ∀ x∈S.image Prod.fst,(S.filter fun a=>a.1=x).card≤B) :
    S.card ≤ (S.image Prod.fst).card*B := by
  classical
  have he : (S.image Prod.fst).biUnion (fun x=>S.filter fun a=>a.1=x)=S := by
    ext a
    simp only [Finset.mem_biUnion,Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨x,_,ha,_⟩
      exact ha
    · intro ha
      exact ⟨a.1,⟨a,ha,rfl⟩,ha,rfl⟩
  have hd : ∀ i∈S.image Prod.fst,∀ j∈S.image Prod.fst,i≠j →
      Disjoint (S.filter fun a=>a.1=i) (S.filter fun a=>a.1=j) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro a hah hai
    exact hij ((Finset.mem_filter.mp hah).2.symm.trans (Finset.mem_filter.mp hai).2)
  calc
    S.card = ∑ i∈S.image Prod.fst,(S.filter fun a=>a.1=i).card := by
      rw [←Finset.card_biUnion hd,he]
    _ ≤ ∑ i∈S.image Prod.fst,B := Finset.sum_le_sum h
    _ = _ := by simp
#print axioms incidence_lower_bound
end LocalCRTIncidences

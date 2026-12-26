import MixedGapClosure
open scoped BigOperators
namespace Erdos287

/-- The signs of adjacent changed sites necessarily alternate:
    two removals would contradict the final gap rule; two additions
    would contradict the original one. -/
theorem change_signs_alternate (A B:Finset ℕ) (a b i:ℕ)
    (hgA:gapSafe A a b) (hgB:gapSafe B a b)
    (hi : a ≤ i) (hj : i < b)
    (h1:i∈(A\B)∪(B\A)) (h2:i+1∈(A\B)∪(B\A)) :
    (i∈A\B ∧ i+1∈B\A) ∨ (i∈B\A ∧ i+1∈A\B) := by
  classical
  have hga := hgA.2.2 i hi hj
  have hgb := hgB.2.2 i hi hj
  simp only [Finset.mem_union,Finset.mem_sdiff] at h1 h2 ⊢
  tauto

/-- An ordered run of consecutively changed sites alternates
    memberships in A and B. -/
theorem changed_run_alternates (A B:Finset ℕ) (a b n k:ℕ)
    (hgA:gapSafe A a b) (hgB:gapSafe B a b)
    (hlo:a≤n) (hhi:n+k≤b)
    (hchanged:∀ j≤k,n+j∈(A\B)∪(B\A)) :
    ∀ j<k,(n+j∈A\B ∧ n+j+1∈B\A) ∨
      (n+j∈B\A ∧ n+j+1∈A\B) := by
  intro j hj
  refine change_signs_alternate A B a b (n+j) hgA hgB (by omega) (by omega) (hchanged j hj.le) ?_
  rw [Nat.add_assoc]
  exact hchanged (j+1) (by omega)

/-- A full even consecutive changed run can be paired locally by
    2j and 2j+1. The count of equal-sign sites is exactly balanced
    without any modular assumption. -/
theorem even_run_opposite_pair (A B:Finset ℕ) (a b n k:ℕ)
    (hgA:gapSafe A a b) (hgB:gapSafe B a b)
    (hlo:a≤n) (hhi:n+2*k≤b)
    (hchanged:∀ j<2*k,n+j∈(A\B)∪(B\A)) :
    ∀ j<k,(n+2*j∈A\B ∧ n+2*j+1∈B\A) ∨
      (n+2*j∈B\A ∧ n+2*j+1∈A\B) := by
  intro j hj
  refine change_signs_alternate A B a b (n+2*j) hgA hgB (by omega) (by omega) (hchanged (2*j) (by omega)) ?_
  rw [Nat.add_assoc]
  exact hchanged (2*j+1) (by omega)

#print axioms change_signs_alternate
#print axioms changed_run_alternates
#print axioms even_run_opposite_pair
end Erdos287

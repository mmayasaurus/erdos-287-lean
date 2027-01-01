import Mathlib.Tactic
open scoped BigOperators
/-- Exact residual geometry for a tail of a given length.
A tail with gaps at most two must hit every disjoint pair.
A restricted arithmetic reservoir of smaller cardinality
therefore cannot complete it, regardless of target mass. -/
theorem croot_thin_tail_count (S U:Finset ℕ) (a k:ℕ)
    (hS:S⊆U)
    (hg:∀ i<k,a+2*i∈S∨a+2*i+1∈S):
    k≤U.card := by
  classical
  let f:=fun i:ℕ=>if a+2*i∈S then a+2*i else a+2*i+1
  have hmem:∀ i∈Finset.range k,f i∈S:=by
    intro i hi
    unfold f
    split
    · assumption
    · exact (hg i (Finset.mem_range.mp hi)).resolve_left (by assumption)
  have hi:Set.InjOn f (Finset.range k):=by
    intro i hi j hj he
    have h1:a+2*i≤f i∧f i≤a+2*i+1:=by unfold f;split <;> omega
    have h2:a+2*j≤f j∧f j≤a+2*j+1:=by unfold f;split <;> omega
    omega
  have hsub:(Finset.range k).image f⊆U:=by
    intro n hn
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hn
    exact hS (hmem i hi)
  have h:=Finset.card_le_card hsub
  rwa [Finset.card_image_of_injOn hi,Finset.card_range] at h
#print axioms croot_thin_tail_count

import ResidueRunComponents
open scoped BigOperators
/-- Partition a residue-preserving change into removed and added sites.
If the row admits no short nontrivial signed relation on active
weights, bounded-size moves cannot change the active mask. -/
theorem short_move_active_invariance {G : Type*} [AddCommGroup G] [DecidableEq G]
    (w : ℕ→G) (A B : Finset ℕ) (K : ℕ)
    (hA : (A\B).card≤K) (hB : (B\A).card≤K)
    (he : (∑ i∈A,w i)=∑ i∈B,w i)
    (hr : ∀ R S : Finset ℕ,Disjoint R S → R.card≤K → S.card≤K →
      (∀ i∈R,w i≠0) → (∀ i∈S,w i≠0) →
      (∑ i∈R,w i)=(∑ i∈S,w i) → R=∅ ∧ S=∅) :
    A.filter (fun i=>w i≠0)=B.filter (fun i=>w i≠0) := by
  classical
  let R := (A\B).filter (fun i=>w i≠0)
  let S := (B\A).filter (fun i=>w i≠0)
  have hR : R.card≤K := (Finset.card_filter_le _ _).trans hA
  have hS : S.card≤K := (Finset.card_filter_le _ _).trans hB
  have hd : Disjoint R S := Finset.disjoint_left.mpr (fun i hi hj=>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).2
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1).1)
  have he1 := Finset.sum_sdiff (f:=w) (Finset.inter_subset_left : A∩B⊆A)
  have he2 := Finset.sum_sdiff (f:=w) (Finset.inter_subset_right : A∩B⊆B)
  have h1 : A\(A∩B)=A\B := by ext i; simp
  have h2 : B\(A∩B)=B\A := by ext i; simp
  rw [h1] at he1
  rw [h2] at he2
  have heq : (∑ i∈A\B,w i)=∑ i∈B\A,w i := by
    apply add_right_cancel (b:=∑ i∈A∩B,w i)
    rw [he1,he2,he]
  have hRf : (∑ i∈R,w i)=∑ i∈A\B,w i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hno
    by_contra hh
    exact hno (Finset.mem_filter.mpr ⟨hi,hh⟩)
  have hSf : (∑ i∈S,w i)=∑ i∈B\A,w i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hno
    by_contra hh
    exact hno (Finset.mem_filter.mpr ⟨hi,hh⟩)
  obtain ⟨hRe,hSe⟩ := hr R S hd hR hS
    (fun i hi=>(Finset.mem_filter.mp hi).2)
    (fun i hi=>(Finset.mem_filter.mp hi).2) (by rw [hRf,hSf,heq])
  ext i
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hi,hw⟩
    refine ⟨?_,hw⟩
    by_contra hn
    have hm : i∈R := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hi,hn⟩,hw⟩
    rw [hRe] at hm
    exact Finset.notMem_empty i hm
  · rintro ⟨hi,hw⟩
    refine ⟨?_,hw⟩
    by_contra hn
    have hm : i∈S := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hi,hn⟩,hw⟩
    rw [hSe] at hm
    exact Finset.notMem_empty i hm
#print axioms short_move_active_invariance

import GreedyZeroSumBlock
import IndependentZeroFlips
open scoped BigOperators
section
variable {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ} [NeZero p]
/-- Transfer the distinct-residue zero-sum block guarantee back to actual
positional binary masks. Every such block provides a nontrivial row-preserving flip. -/
theorem greedy_mask_flip (hp : p.Prime) (w : I→ZMod p) (x : I→Bool)
    (A B : Finset I) (hd : Disjoint A B)
    (hinj : Set.InjOn (signedWeight w x) (↑(A∪B):Set I))
    (hz : ∀ i∈A∪B,signedWeight w x i≠0)
    (n k : ℕ) (hn : 0<n) (hAs : k<A.card) (hBs : k<B.card)
    (hAc : p≤1+n*(A.card-k)) (hBc : p≤1+n*(B.card-k))
    (hpow : p*(2*n)^k < 2*(2*n+1)^k) :
    ∃ C⊆A∪B,C.Nonempty ∧ maskMass w (flipMask x C)=maskMass w x := by
  classical
  let a := A.image (signedWeight w x)
  let b := B.image (signedWeight w x)
  have ha : a.card=A.card := Finset.card_image_of_injOn (fun i hi j hj he=>hinj (Finset.mem_union_left _ hi) (Finset.mem_union_left _ hj) he)
  have hb : b.card=B.card := Finset.card_image_of_injOn (fun i hi j hj he=>hinj (Finset.mem_union_right _ hi) (Finset.mem_union_right _ hj) he)
  have hab : Disjoint a b := by
    apply Finset.disjoint_left.mpr
    intro z hza hzb
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hza
    obtain ⟨j,hj,hf⟩ := Finset.mem_image.mp hzb
    have hie : i=j := hinj (Finset.mem_union_left _ hi) (Finset.mem_union_right _ hj) (he.trans hf.symm)
    exact Finset.disjoint_left.mp hd (hie ▸ hi) hj
  have hza : 0∉a := by
    intro he
    obtain ⟨i,hi,h0⟩ := Finset.mem_image.mp he
    exact hz i (Finset.mem_union_left _ hi) h0
  have hzb : 0∉b := by
    intro he
    obtain ⟨i,hi,h0⟩ := Finset.mem_image.mp he
    exact hz i (Finset.mem_union_right _ hi) h0
  obtain ⟨D,hD,hDn,hDz⟩ := greedy_zero_sum_blocks hp a b hab hza hzb n k hn
      (ha.symm ▸ hAs) (hb.symm ▸ hBs) (ha.symm ▸ hAc) (hb.symm ▸ hBc) hpow
  let C := (A∪B).filter fun i=>signedWeight w x i∈D
  have hC : C⊆A∪B := Finset.filter_subset _ _
  have him : C.image (signedWeight w x)=D := by
    ext z
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hi).2
    · intro h
      have hh := hD h
      rw [←Finset.image_union] at hh
      obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hh
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,he ▸ h⟩,he⟩
  have hnC : C.Nonempty := by
    obtain ⟨z,hzD⟩ := hDn
    rw [←him] at hzD
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hzD
    exact ⟨i,hi⟩
  have hsum : ∑ i∈C,signedWeight w x i=0 := by
    rw [←hDz,←him,Finset.sum_image]
    exact fun i hi j hj he=>hinj (hC hi) (hC hj) he
  have hh := signed_flip_change w x C
  rw [hsum,sub_eq_zero] at hh
  exact ⟨C,hC,hnC,hh.symm⟩
#print axioms greedy_mask_flip
end

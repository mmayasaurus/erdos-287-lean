import GreedyResidueExpansion
import AnchoredSumset
open scoped BigOperators Pointwise
section
variable {p : ℕ} [NeZero p]
theorem two_majority_zero_sum (A B : Finset (ZMod p))
    (hd : Disjoint A B) (hA : p+1<2*(subsetSums A).card)
    (hB : p+1<2*(subsetSums B).card) :
    ∃ C⊆A∪B,C.Nonempty ∧ (∑ x∈C,x)=0 := by
  classical
  let X := (subsetSums A).erase 0
  let Y := subsetSums B
  have hx : X.card+1=(subsetSums A).card := by
    have h0 : 0∈subsetSums A := Finset.mem_image.mpr ⟨∅,by simp,by simp⟩
    dsimp [X]
    rw [Finset.card_erase_of_mem h0]
    have hp := Finset.card_pos.mpr (subsetSums_nonempty A)
    omega
  have h : Fintype.card (ZMod p)<X.card+Y.card := by
    rw [ZMod.card]
    dsimp [Y]
    omega
  obtain ⟨a,ha,b,hb,he⟩ := Erdos287.anchored_sumset_witness X Y 0 h
  have ha0 : a≠0 := fun hn=> (Finset.mem_erase.mp ha).1 hn
  obtain ⟨C,hC,hCs⟩ := Finset.mem_image.mp (Finset.mem_erase.mp ha).2
  obtain ⟨D,hD,hDs⟩ := Finset.mem_image.mp hb
  have hCA := Finset.mem_powerset.mp hC
  have hDB := Finset.mem_powerset.mp hD
  refine ⟨C∪D,Finset.union_subset_union hCA hDB,?_,?_⟩
  · have hn : C.Nonempty := by
      by_contra h
      have hempty : C=∅ := Finset.not_nonempty_iff_eq_empty.mp h
      subst C
      simp at hCs
      exact ha0 hCs.symm
    exact hn.mono Finset.subset_union_left
  · rw [Finset.sum_union (hd.mono hCA hDB),hCs,hDs,he]
#print axioms two_majority_zero_sum

theorem majority_plus_one (hp : p.Prime) (T : Finset (ZMod p))
    (hz : 0∉T) (n k : ℕ) (hn : 0<n) (hsize : k<T.card)
    (hcap : p≤1+n*(T.card-k))
    (hpow : p*(2*n)^k < 2*(2*n+1)^k) :
    p+1<2*(subsetSums T).card := by
  obtain ⟨A,hA,hcard,hbig⟩ := greedy_majority hp T hz n k hn hsize hcap hpow
  have hlt : A.card<T.card := by omega
  obtain ⟨z,hzT,hzA⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hnz : z≠0 := fun he=>hz (he ▸ hzT)
  have h := extra_residue_growth hp A z hzA hnz
  have hsub : insert z A⊆T := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hzT
    · exact hA hi
  have hh := h.trans (Finset.card_le_card (subsetSums_mono hsub))
  have hp3 : 2≤p := hp.two_le
  omega
#print axioms majority_plus_one
/-- An explicit integer certificate forces a nonempty zero-sum subset
of two disjoint blocks of distinct nonzero residues. -/
theorem greedy_zero_sum_blocks (hp : p.Prime) (A B : Finset (ZMod p))
    (hd : Disjoint A B) (ha : 0∉A) (hb : 0∉B) (n k : ℕ) (hn : 0<n)
    (hAs : k<A.card) (hBs : k<B.card)
    (hAc : p≤1+n*(A.card-k)) (hBc : p≤1+n*(B.card-k))
    (hpow : p*(2*n)^k < 2*(2*n+1)^k) :
    ∃ C⊆A∪B,C.Nonempty ∧ (∑ x∈C,x)=0 := by
  exact two_majority_zero_sum A B hd
    (majority_plus_one hp A ha n k hn hAs hAc hpow)
    (majority_plus_one hp B hb n k hn hBs hBc hpow)
#print axioms greedy_zero_sum_blocks
end

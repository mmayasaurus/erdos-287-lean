import ResidueGrowthAverage
open scoped BigOperators Pointwise
section
variable {p : ℕ} [NeZero p]
def subsetSums (A : Finset (ZMod p)) : Finset (ZMod p) :=
  A.powerset.image fun S=>∑ i∈S,i
theorem subsetSums_mono {A B : Finset (ZMod p)} (h : A⊆B) :
    subsetSums A⊆subsetSums B := by
  intro z hz
  obtain ⟨S,hs,he⟩ := Finset.mem_image.mp hz
  exact Finset.mem_image.mpr ⟨S,Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hs).trans h),he⟩
theorem subsetSums_nonempty (A : Finset (ZMod p)) : (subsetSums A).Nonempty := by
  refine ⟨0,Finset.mem_image.mpr ⟨∅,by simp,by simp⟩⟩
theorem subsetSums_insert_lower (A : Finset (ZMod p)) (z : ZMod p) (hz : z∉A) :
    subsetSums A∪translateSet (subsetSums A) z⊆subsetSums (insert z A) := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx|hx
  · exact subsetSums_mono (Finset.subset_insert _ _) hx
  · obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hx
    obtain ⟨B,hb,hB⟩ := Finset.mem_image.mp ha
    have hbA := Finset.mem_powerset.mp hb
    have hzB : z∉B := fun h=>hz (hbA h)
    refine Finset.mem_image.mpr ⟨insert z B,Finset.mem_powerset.mpr (Finset.insert_subset_insert _ hbA),?_⟩
    rw [Finset.sum_insert hzB,hB,add_comm,he]
/-- Greedy exact growth step for a set of available distinct unused residues. -/
theorem greedy_subset_step (hp : p.Prime) (A T : Finset (ZMod p)) (n : ℕ)
    (hdis : Disjoint A T) (hz : 0∉T) (hT : T.Nonempty)
    (hn : p≤1+n*T.card) (hhalf : 2*(subsetSums A).card≤p) :
    ∃ z∈T, (2*n+1)*(subsetSums A).card≤2*n*(subsetSums (insert z A)).card := by
  obtain ⟨z,ht,hg⟩ := available_growth_step hp (subsetSums A) T hz hT n hn hhalf
  refine ⟨z,ht,hg.trans ?_⟩
  exact Nat.mul_le_mul_left _ (Finset.card_le_card (subsetSums_insert_lower A z (fun ha=>Finset.disjoint_left.mp hdis ha ht)))
#print axioms greedy_subset_step
end

section
variable {p : ℕ} [NeZero p]
/-- Greedy amplification, with all inequalities integral. The threshold
is either reached or the exact multiplicative growth is certified. -/
theorem greedy_expansion (hp : p.Prime) (T : Finset (ZMod p))
    (hzero : 0∉T) (n k : ℕ) (hn : 0<n)
    (hsize : k<T.card) (hcap : p≤1+n*(T.card-k)) :
    ∃ A⊆T,A.card≤k ∧ (p<2*(subsetSums A).card ∨
      (2*n+1)^k≤(2*n)^k*(subsetSums A).card) := by
  induction k with
  | zero =>
    refine ⟨∅,Finset.empty_subset _,by simp,Or.inr ?_⟩
    simp [subsetSums]
  | succ k ih =>
    have hc : p≤1+n*(T.card-k) := by
      have h := Nat.mul_le_mul_left n (show T.card-(k+1)≤T.card-k by omega)
      omega
    obtain ⟨A,hA,hcard,hbig|hsmall⟩ := ih (by omega) hc
    · exact ⟨A,hA,by omega,Or.inl hbig⟩
    · by_cases hlarge : p<2*(subsetSums A).card
      · exact ⟨A,hA,by omega,Or.inl hlarge⟩
      let U := T\A
      have hU : U.card=T.card-A.card := Finset.card_sdiff_of_subset hA
      have hUn : U.Nonempty := by
        apply Finset.card_pos.mp
        omega
      have hz : 0∉U := fun h=>hzero (Finset.mem_sdiff.mp h).1
      have hdis : Disjoint A U := Finset.disjoint_left.mpr
        (fun _ ha hu=>(Finset.mem_sdiff.mp hu).2 ha)
      have hcap' : p≤1+n*U.card := by
        have hh := Nat.mul_le_mul_left n (show T.card-(k+1)≤U.card by omega)
        omega
      obtain ⟨z,hzU,hg⟩ := greedy_subset_step hp A U n hdis hz hUn hcap' (by omega)
      obtain ⟨hzT,hzA⟩ := Finset.mem_sdiff.mp hzU
      refine ⟨insert z A,(by intro i hi; rcases Finset.mem_insert.mp hi with rfl|hi; exact hzT; exact hA hi),?_,Or.inr ?_⟩
      · rw [Finset.card_insert_of_notMem hzA]; omega
      · calc
          (2*n+1)^(k+1) = (2*n+1)^k*(2*n+1) := by rw [pow_succ]
          _ ≤ ((2*n)^k*(subsetSums A).card)*(2*n+1) := Nat.mul_le_mul_right _ hsmall
          _ = (2*n)^k*((2*n+1)*(subsetSums A).card) := by ring
          _ ≤ (2*n)^k*(2*n*(subsetSums (insert z A)).card) := Nat.mul_le_mul_left _ hg
          _ = (2*n)^(k+1)*(subsetSums (insert z A)).card := by rw [pow_succ]; ring
#print axioms greedy_expansion
end

section
variable {p : ℕ} [NeZero p]
/-- Exact threshold, no logarithmic estimate required. -/
theorem greedy_majority (hp : p.Prime) (T : Finset (ZMod p))
    (hz : 0∉T) (n k : ℕ) (hn : 0<n) (hsize : k<T.card)
    (hcap : p≤1+n*(T.card-k))
    (hpow : p*(2*n)^k < 2*(2*n+1)^k) :
    ∃ A⊆T,A.card≤k ∧ p<2*(subsetSums A).card := by
  obtain ⟨A,hA,hcard,hbig|hsmall⟩ := greedy_expansion hp T hz n k hn hsize hcap
  · exact ⟨A,hA,hcard,hbig⟩
  · refine ⟨A,hA,hcard,?_⟩
    by_contra h
    have hm : 2*(subsetSums A).card≤p := by omega
    have hh : 2*(2*n+1)^k≤p*(2*n)^k := by
      calc
        _ ≤ 2*((2*n)^k*(subsetSums A).card) := Nat.mul_le_mul_left _ hsmall
        _ = (2*n)^k*(2*(subsetSums A).card) := by ring
        _ ≤ (2*n)^k*p := Nat.mul_le_mul_left _ hm
        _ = _ := by ring
    exact (not_le_of_gt hpow) hh
#print axioms greedy_majority

/-- Adding an unused nonzero residue either grows the menu by one or it
already occupies the whole field. -/
theorem extra_residue_growth (hp : p.Prime) (A : Finset (ZMod p)) (z : ZMod p)
    (hza : z∉A) (hz : z≠0) :
    min p ((subsetSums A).card+1)≤(subsetSums (insert z A)).card := by
  have h := ZMod.cauchy_davenport hp (subsetSums_nonempty A)
      (show ({0,z}:Finset (ZMod p)).Nonempty from ⟨0,by simp⟩)
  have hc : ({0,z}:Finset (ZMod p)).card=2 := by simp [hz.symm]
  rw [hc] at h
  have hsub : subsetSums A+({0,z}:Finset (ZMod p))⊆subsetSums (insert z A) := by
    intro a ha
    obtain ⟨b,hb,c,hc,he⟩ := Finset.mem_add.mp ha
    rcases Finset.mem_insert.mp hc with rfl|hc
    · rw [add_zero] at he
      exact subsetSums_mono (Finset.subset_insert _ _) (he ▸ hb)
    · have hec : c=z := Finset.mem_singleton.mp hc
      subst c
      exact subsetSums_insert_lower A z hza (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b,hb,he⟩))
  have hh := h.trans (Finset.card_le_card hsub)
  convert hh using 1
  omega
#print axioms extra_residue_growth
end

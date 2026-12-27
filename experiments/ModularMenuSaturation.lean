import MaximalLayerDifference
open scoped BigOperators
namespace Erdos287

/-- If an unrestricted complement can realize all residues, then
any prescribed choices of its removed sites can be completed. -/
theorem modular_prescribed_completion (J U A:Finset ℕ) (p:ℕ) (w:ℕ→ZMod p) (t:ZMod p)
    (hU:U⊆J) (hA:A⊆U)
    (hcover:∀ r:ZMod p,∃ B⊆J\U,∑ j∈B,w j=r):
    ∃ S⊆J,S∩U=A ∧ ∑ j∈S,w j=t := by
  classical
  obtain ⟨B,hB,hres⟩:=hcover (t-∑ j∈A,w j)
  refine ⟨A∪B,Finset.union_subset (hA.trans hU) (hB.trans Finset.sdiff_subset),?_,?_⟩
  · ext j
    simp only [Finset.mem_inter,Finset.mem_union]
    constructor
    · rintro ⟨hj,hU'⟩
      exact hj.elim id (fun h=>False.elim ((Finset.mem_sdiff.mp (hB h)).2 hU'))
    · intro h
      exact ⟨Or.inl h,hA h⟩
  · have hd:Disjoint A B:=by
      apply Finset.disjoint_left.mpr
      intro j hj hBj
      exact (Finset.mem_sdiff.mp (hB hBj)).2 (hA hj)
    rw [Finset.sum_union hd,hres]
    abel

/-- Coverage on the complement of a maximal-layer carrier pool,
together with one unit cleared weight in that pool, gives an actual
pair of modularly admissible choices whose mass difference retains
the whole prime-power layer. -/
theorem modular_menu_retains_layer (J U:Finset ℕ) (p q e C:ℕ) (w:ℕ→ZMod p) (v:ℕ→ℤ)
    (t:ZMod p) (j:ℕ) (hU:U⊆J) (hj:j∈U) (hC:0<C) (hq:q.Prime) (hpow:q^e∣C)
    (hv:¬(q:ℤ)∣v j) (hout:∀ k∈J\U,(q:ℤ)∣v k)
    (hcover:∀ r:ZMod p,∃ B⊆J\U,∑ k∈B,w k=r):
    ∃ A⊆J,∃ B⊆J,(∑ k∈A,w k)=t ∧ (∑ k∈B,w k)=t ∧
      q^e∣((((∑ k∈A,v k)-(∑ k∈B,v k):ℤ):ℚ)/(C:ℚ)).den := by
  classical
  obtain ⟨A,hA,hAi,hAt⟩:=modular_prescribed_completion J U {j} p w t hU
     (Finset.singleton_subset_iff.mpr hj) hcover
  obtain ⟨B,hB,hBi,hBt⟩:=modular_prescribed_completion J U ∅ p w t hU (Finset.empty_subset _) hcover
  refine ⟨A,hA,B,hB,hAt,hBt,?_⟩
  apply prime_layer_survives _ C q e hC hq hpow
  have hja:j∈A:=by
    have he:j∈A∩U:=by rw [hAi];simp
    exact (Finset.mem_inter.mp he).1
  have hAout:∀ k∈A.erase j,(q:ℤ)∣v k:=by
    intro k hk
    apply hout k
    refine Finset.mem_sdiff.mpr ⟨hA (Finset.mem_of_mem_erase hk),?_⟩
    intro hku
    have hh:k∈A∩U:=Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hk,hku⟩
    rw [hAi] at hh
    exact (Finset.ne_of_mem_erase hk) (Finset.mem_singleton.mp hh)
  have hBout:∀ k∈B,(q:ℤ)∣v k:=by
    intro k hk
    apply hout k
    refine Finset.mem_sdiff.mpr ⟨hB hk,?_⟩
    intro hu
    have he:k∈B∩U:=Finset.mem_inter.mpr ⟨hk,hu⟩
    rw [hBi] at he
    exact Finset.notMem_empty _ he
  intro h
  have h1:(q:ℤ)∣∑ k∈A.erase j,v k:=Finset.dvd_sum hAout
  have h2:(q:ℤ)∣∑ k∈B,v k:=Finset.dvd_sum hBout
  have h3:=dvd_add h h2
  have h4:=dvd_sub h3 h1
  have he:=Finset.add_sum_erase A v hja
  have hh:((∑ k∈A,v k)-(∑ k∈B,v k)+(∑ k∈B,v k))-(∑ k∈A.erase j,v k)=v j:=by linarith
  rw [hh] at h4
  exact hv h4
#print axioms modular_prescribed_completion
#print axioms modular_menu_retains_layer
end Erdos287

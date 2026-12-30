import CompactLowerUnconditional
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
/-- An arbitrary separated interior pool may contain odd sites,
provided their neighbors are reserved. -/
def mixedMandatory (A B:ℕ) (U:Finset ℕ):Finset ℕ :=
  (mandatoryBand A B\U) ∪ (U.image (fun d=>d-1)) ∪ (U.image (fun d=>d+1))

theorem mixed_mandatory_geometry (A B:ℕ) (U:Finset ℕ)
    (hAB:A≤B) (hU:∀ d∈U,A<d∧d<B) (hsep:∀ d∈U,d+1∉U):
    mixedMandatory A B U⊆Finset.Icc A B\U ∧ compactGapSafe (mixedMandatory A B U) A B := by
  have hI:∀ d∈U,d-1∈Finset.Icc A B\U ∧ d+1∈Finset.Icc A B\U:=by
    intro d hd
    have h:=hU d hd
    constructor
    · apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_Icc.mpr (by omega),?_⟩
      intro hh
      have he:d-1+1=d:=by omega
      exact hsep (d-1) hh (he.symm ▸ hd)
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (by omega),hsep d hd⟩
  have hsub: mixedMandatory A B U⊆Finset.Icc A B\U:=by
    unfold mixedMandatory
    apply Finset.union_subset (Finset.union_subset ?_ ?_) ?_
    · intro d hd
      obtain ⟨hm,hn⟩:=Finset.mem_sdiff.mp hd
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hm).1,hn⟩
    · intro d hd
      obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hd
      exact (hI k hk).1
    · intro d hd
      obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hd
      exact (hI k hk).2
  refine ⟨hsub,?_,?_,?_⟩
  · apply Finset.mem_union_left
    apply Finset.mem_union_left
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hAB⟩,Or.inr (Or.inl rfl)⟩,fun h=>lt_irrefl A (hU A h).1⟩
  · apply Finset.mem_union_left
    apply Finset.mem_union_left
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hAB,le_rfl⟩,Or.inr (Or.inr rfl)⟩,fun h=>lt_irrefl B (hU B h).2⟩
  · intro d hd hB
    by_cases h:d∈U
    · exact Or.inr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d,h,rfl⟩))
    by_cases hh:d+1∈U
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d+1,hh,by omega⟩)))
    have hg:= (mandatory_gap A B hAB (mandatoryBand A B) (by rfl)).2.2 d hd hB
    exact hg.imp (fun hd'=>Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hd',h⟩)))
      (fun hd'=>Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hd',hh⟩)))

theorem mixed_mandatory_mass (A B:ℕ) (U:Finset ℕ) (hA:0<A)
    (hU:∀ d∈U,A<d∧d<B):
    bandMass (mixedMandatory A B U)≤bandMass (mandatoryBand A B)+2*(U.card:ℚ)/A := by
  have hu1:∀ d∈U.image (fun d=>d-1),A≤d:=by
    intro d hd
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hd
    have :=(hU k hk).1
    omega
  have hu2:∀ d∈U.image (fun d=>d+1),A≤d:=by
    intro d hd
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hd
    have :=(hU k hk).1
    omega
  have h1:=bandMass_le_card _ A hA hu1
  have h2:=bandMass_le_card _ A hA hu2
  have hc1:((U.image (fun d=>d-1)).card:ℚ)≤U.card:=by exact_mod_cast Finset.card_image_le
  have hc2:((U.image (fun d=>d+1)).card:ℚ)≤U.card:=by exact_mod_cast Finset.card_image_le
  have ha:(0:ℚ)<A:=by exact_mod_cast hA
  have hh1:=h1.trans (div_le_div_of_nonneg_right hc1 ha.le)
  have hh2:=h2.trans (div_le_div_of_nonneg_right hc2 ha.le)
  have hu:∀ X Y:Finset ℕ,bandMass (X∪Y)≤bandMass X+bandMass Y:=by
    intro X Y
    have hd:Disjoint X (Y\X):=Finset.disjoint_left.mpr (fun d ha hb=>(Finset.mem_sdiff.mp hb).2 ha)
    have he:X∪(Y\X)=X∪Y:=by ext d;simp
    have hh:bandMass (X∪Y)=bandMass X+bandMass (Y\X):=by rw [←he];unfold bandMass;rw [Finset.sum_union hd]
    have hm:=bandMass_mono (Finset.sdiff_subset:Y\X⊆Y)
    linarith
  have hm:=bandMass_mono (Finset.sdiff_subset:mandatoryBand A B\U⊆mandatoryBand A B)
  have h3:=hu (mandatoryBand A B\U) (U.image fun d=>d-1)
  have h4:=hu ((mandatoryBand A B\U)∪(U.image fun d=>d-1)) (U.image fun d=>d+1)
  unfold mixedMandatory
  rw [mul_div_assoc]
  linarith
#print axioms mixed_mandatory_geometry
#print axioms mixed_mandatory_mass
end Erdos287.FreeLayerLift

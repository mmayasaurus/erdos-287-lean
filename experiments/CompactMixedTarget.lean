import CompactMixedPoolStart
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

theorem mixed_start_target (A B:ℕ) (U:Finset ℕ) (z:ℚ) (hA:0<A) (hAB:A≤B)
    (hU:∀ d∈U,A<d∧d<B) (hsep:∀ d∈U,d+1∉U)
    (hm:bandMass (mandatoryBand A B)+2*(U.card:ℚ)/A≤z)
    (hf:z≤bandMass (Finset.Icc A B\U)):
    ∃ S⊆Finset.Icc A B\U,compactGapSafe S A B ∧ bandMass S≤z ∧
      z≤bandMass S+1/(A:ℚ) ∧ ∀ d∈U,d-1∈S∧d+1∈S := by
  let M:=mixedMandatory A B U
  let C:=Finset.Icc A B\U
  let V:=C\M
  obtain ⟨hMC,hg⟩:=mixed_mandatory_geometry A B U hAB hU hsep
  have hM:bandMass M≤z:=(mixed_mandatory_mass A B U hA hU).trans hm
  have hdis:Disjoint M V:=Finset.disjoint_left.mpr (fun d hd hf=>(Finset.mem_sdiff.mp hf).2 hd)
  have hu:M∪V=C:=Finset.union_sdiff_of_subset hMC
  have hsum:bandMass C=bandMass M+bandMass V:=by rw [←hu];unfold bandMass;rw [Finset.sum_union hdis]
  have hw:∀ d∈V,0≤(1:ℚ)/d∧(1:ℚ)/d≤1/A:=by
    intro d hd
    have hd':=Finset.mem_Icc.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hd).1).1
    have ha:(0:ℚ)<A:=by exact_mod_cast hA
    have hb:(A:ℚ)≤d:=by exact_mod_cast hd'.1
    exact ⟨by positivity,one_div_le_one_div_of_le ha hb⟩
  obtain ⟨T,hT,h1,h2⟩:=greedy_rat_subset V (fun d=>(1:ℚ)/d) (1/A) (by positivity) hw (z-bandMass M)
    (by linarith) (by unfold bandMass at hsum;change z≤bandMass C at hf;unfold bandMass at hf;unfold bandMass;linarith)
  let S:=M∪T
  have hMS:M⊆S:=Finset.subset_union_left
  have hSC:S⊆C:=Finset.union_subset hMC (hT.trans Finset.sdiff_subset)
  have hdisT:Disjoint M T:=hdis.mono_right hT
  have hmass:bandMass S=bandMass M+∑ d∈T,(1:ℚ)/d:=by unfold S bandMass;rw [Finset.sum_union hdisT]
  refine ⟨S,hSC,⟨hMS hg.1,hMS hg.2.1,fun d hd hb=>(hg.2.2 d hd hb).imp (fun h=>hMS h) (fun h=>hMS h)⟩,?_,?_,?_⟩
  · rw [hmass];linarith
  · rw [hmass];linarith
  · intro d hd
    constructor <;> apply hMS
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d,hd,rfl⟩))
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d,hd,rfl⟩)


#print axioms mixed_start_target
end Erdos287.FreeLayerLift

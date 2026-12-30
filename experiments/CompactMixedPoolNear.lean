import CompactMixedPoolStart
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

theorem mixed_start_near (A B:ℕ) (U:Finset ℕ) (hA:0<A) (hAB:A≤B)
    (hU:∀ d∈U,A<d∧d<B) (hsep:∀ d∈U,d+1∉U)
    (hm:bandMass (mandatoryBand A B)+2*(U.card:ℚ)/A≤1)
    (hf:1≤bandMass (Finset.Icc A B\U)):
    ∃ S⊆Finset.Icc A B\U,compactGapSafe S A B ∧ bandMass S≤1 ∧
      1≤bandMass S+1/(A:ℚ) ∧ ∀ d∈U,d-1∈S∧d+1∈S := by
  let M:=mixedMandatory A B U
  let C:=Finset.Icc A B\U
  let V:=C\M
  obtain ⟨hMC,hg⟩:=mixed_mandatory_geometry A B U hAB hU hsep
  have hM:bandMass M≤1:=(mixed_mandatory_mass A B U hA hU).trans hm
  have hdis:Disjoint M V:=Finset.disjoint_left.mpr (fun d hd hf=>(Finset.mem_sdiff.mp hf).2 hd)
  have hu:M∪V=C:=Finset.union_sdiff_of_subset hMC
  have hsum:bandMass C=bandMass M+bandMass V:=by rw [←hu];unfold bandMass;rw [Finset.sum_union hdis]
  have hw:∀ d∈V,0≤(1:ℚ)/d∧(1:ℚ)/d≤1/A:=by
    intro d hd
    have hd':=Finset.mem_Icc.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hd).1).1
    have ha:(0:ℚ)<A:=by exact_mod_cast hA
    have hb:(A:ℚ)≤d:=by exact_mod_cast hd'.1
    exact ⟨by positivity,one_div_le_one_div_of_le ha hb⟩
  obtain ⟨T,hT,h1,h2⟩:=greedy_rat_subset V (fun d=>(1:ℚ)/d) (1/A) (by positivity) hw (1-bandMass M)
    (by linarith) (by unfold bandMass at hsum;change 1≤bandMass C at hf;unfold bandMass at hf;unfold bandMass;linarith)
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

theorem mixed_repair_mass (S U T:Finset ℕ) (A:ℕ) (hA:0<A) (hT:T⊆U)
    (hU:∀ d∈U,A≤d):
    |bandMass ((S\U)∪T)-bandMass S|≤(U.card:ℚ)/A := by
  have hbound:=bandMass_le_card U A hA hU
  have hdis:Disjoint (S\U) T:=Finset.disjoint_left.mpr (fun d hd ht=>(Finset.mem_sdiff.mp hd).2 (hT ht))
  have h1:bandMass ((S\U)∪T)=bandMass (S\U)+bandMass T := by unfold bandMass; rw [Finset.sum_union hdis]
  have h2:bandMass S=bandMass (S\U)+bandMass (S∩U) := by
    unfold bandMass
    have hh:=Finset.sum_sdiff (f:=fun d:ℕ=>(1:ℚ)/d) (Finset.inter_subset_left:S∩U⊆S)
    have he:S\(S∩U)=S\U:=by ext d;simp
    rw [he] at hh
    exact hh.symm
  have ht:=bandMass_mono hT
  have hs:=bandMass_mono (Finset.inter_subset_right:S∩U⊆U)
  have ht0:=bandMass_nonneg T
  have hs0:=bandMass_nonneg (S∩U)
  rw [h1,h2,abs_le]
  constructor <;> linarith

theorem mixed_pool_near (A B:ℕ) (I:Finset ℕ) (U:ℕ→Finset ℕ) (w:ℕ→ℤ) (m:ℕ→ℤ)
    (hA:0<A) (hAB:A≤B)
    (hU:∀ d∈I.biUnion U,A<d∧d<B)
    (hsep:∀ d∈I.biUnion U,d+1∉I.biUnion U)
    (hm:bandMass (mandatoryBand A B)+2*((I.biUnion U).card:ℚ)/A≤1)
    (hf:1≤bandMass (Finset.Icc A B\I.biUnion U))
    (hdis:∀ i∈I,∀ j∈I,i≠j→Disjoint (U i) (U j))
    (hcross:∀ i∈I,∀ j∈I,j < i →∀ d∈U j,m i∣w d)
    (hmenu:∀ i∈I,∀ R:ℤ,∃ T⊆U i,m i∣R+∑ d∈T,w d):
    ∃ S⊆Finset.Icc A B,compactGapSafe S A B ∧
      (∀ i∈I,m i∣∑ d∈S,w d) ∧
      |bandMass S-1|≤(1+((I.biUnion U).card:ℚ))/A := by
  obtain ⟨S,hS,hg,h1,h2,hprot⟩:=mixed_start_near A B (I.biUnion U) hA hAB hU hsep hm hf
  have hs':S⊆Finset.Icc A B:=hS.trans Finset.sdiff_subset
  obtain ⟨T,hT,hgT,hmod⟩:=descending_menu_gap_lift S I U A B w m hs' hg
    (fun d hd=>⟨(hU d hd).1,(hU d hd).2,hprot d hd⟩) hsep hdis hcross hmenu
  refine ⟨(S\I.biUnion U)∪T,?_,hgT,hmod,?_⟩
  · apply Finset.union_subset (Finset.sdiff_subset.trans hs')
    exact fun d hd=>Finset.mem_Icc.mpr ⟨(hU d (hT hd)).1.le,(hU d (hT hd)).2.le⟩
  have hdelta:=mixed_repair_mass S (I.biUnion U) T A hA hT (fun d hd=>(hU d hd).1.le)
  rw [abs_le] at hdelta ⊢
  rw [add_div]
  have hn:(0:ℚ)≤1/(A:ℚ):=by positivity
  constructor <;> linarith

#print axioms mixed_pool_near
end Erdos287.FreeLayerLift

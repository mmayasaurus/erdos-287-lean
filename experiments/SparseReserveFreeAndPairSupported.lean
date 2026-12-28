import SparseReserveFineMassSupported
open scoped BigOperators
namespace Erdos287
/-- Delete the common upper endpoints of the fine pairs first.
A disjoint coarse reserve then reduces mass to within one term
of the target, and fine swaps reduce the remaining error. -/
theorem safe_two_stage_mass_supported (A P:Finset ℕ) (E:Finset (ℕ×ℕ)) (C:Finset ℕ) (M B a r K:ℕ) (z:ℚ)
    (hB:B≤M) (ha:0<a) (hM:0<M) (hr:0<r) (hA:A⊆Finset.Icc a M) (hg:compactGapSafe A a M)
    (hP:P⊆Finset.Icc a M) (hpar:∀ d∈P,d%2=0)
    (hsmooth:∀ d∈P,boundedPrimePowers d B)
    (hpass:Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d)
    (hE:∀ w∈E,w.1∈safeEvenReserve P A a M∧w.2∈safeEvenReserve P A a M∧w.1+r≤w.2∧w.2-w.1<K)
    (hdis:(↑E:Set (ℕ×ℕ)).PairwiseDisjoint (fun w=>({w.1,w.2}:Finset ℕ)))
    (hC:C⊆safeEvenReserve P A a M) (hCd:Disjoint C (pairVertices E))
    (hlo:0≤(∑ d∈A,(1:ℚ)/d)-(∑ w∈E,(1:ℚ)/w.2)-z)
    (hhi:(∑ d∈A,(1:ℚ)/d)-(∑ w∈E,(1:ℚ)/w.2)-z≤∑ d∈C,(1:ℚ)/d)
    (hcap:1/(a:ℚ)≤(E.card:ℚ)*r/(M:ℚ)^2):
    ∃ S⊆A,compactGapSafe S a M∧
      (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈S,Nat.lcmUpto M/d)∧
      A \ S ⊆ C ∪ pairVertices E ∧
      0≤(∑ d∈S,(1:ℚ)/d)-z∧(∑ d∈S,(1:ℚ)/d)-z≤(K:ℚ)/(a:ℚ)^2 := by
  classical
  let t:ℚ:=(∑ d∈A,(1:ℚ)/d)-(∑ w∈E,(1:ℚ)/w.2)-z
  obtain ⟨T,hT,htlo,hthi⟩:=subset_mass_near C (fun d=>(1:ℚ)/d) t (1/(a:ℚ)) (by positivity) hlo (fun d hd=>by
    have hmem: d∈P:=(Finset.mem_filter.mp (hC hd)).1
    exact ⟨by positivity,one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast (Finset.mem_Icc.mp (hP hmem)).1)⟩) hhi
  let A':=A\T
  have hTS:T⊆safeEvenReserve P A a M:=hT.trans hC
  have hTA:T⊆A:=fun d hd=>(Finset.mem_filter.mp (hTS hd)).2.2.2.1
  have hTpar:∀ d∈T,d%2=0:=fun d hd=>hpar d (Finset.mem_filter.mp (hTS hd)).1
  have hdel:=safe_even_reserve_delete P A T M B a hB ha hA hg hP hpar hsmooth hpass hTS
  have hpres:∀ d∈safeEvenReserve P A a M,d∈pairVertices E→d∈safeEvenReserve P A' a M:=by
    intro d hd hv
    obtain ⟨hP',ha',hM',hAd,hAl,hAr⟩:=Finset.mem_filter.mp hd
    have hdpar:=hpar d hP'
    have hnot:d∉T:=fun hh=>Finset.disjoint_left.mp hCd (hT hh) hv
    have hl:d-1∉T:=fun hh=>by have hp:=hTpar _ hh;omega
    have hr:d+1∉T:=fun hh=>by have hp:=hTpar _ hh;omega
    exact Finset.mem_filter.mpr ⟨hP',ha',hM',Finset.mem_sdiff.mpr ⟨hAd,hnot⟩,Finset.mem_sdiff.mpr ⟨hAl,hl⟩,Finset.mem_sdiff.mpr ⟨hAr,hr⟩⟩
  have hE':∀ w∈E,w.1∈safeEvenReserve P A' a M∧w.2∈safeEvenReserve P A' a M∧w.1+r≤w.2∧w.2-w.1<K:=by
    intro w hw
    obtain ⟨h1,h2,h3,h4⟩:=hE w hw
    exact ⟨hpres _ h1 (Finset.mem_biUnion.mpr ⟨w,hw,by simp⟩),hpres _ h2 (Finset.mem_biUnion.mpr ⟨w,hw,by simp⟩),h3,h4⟩
  have hsplit:=Finset.sum_sdiff (f:=fun d:ℕ=>(1:ℚ)/d) hTA
  change (∑ d∈A',(1:ℚ)/d)+∑ d∈T,(1:ℚ)/d=∑ d∈A,(1:ℚ)/d at hsplit
  have hres:(∑ d∈A',(1:ℚ)/d)-(∑ w∈E,(1:ℚ)/w.2)-z=t-∑ d∈T,(1:ℚ)/d:=by dsimp [t];linarith
  obtain ⟨S,hS,hg',hp',hsupp,hlo',hhi'⟩:=safe_pair_fine_bracket_supported A' P E M B a r K z hB ha hM hr hdel.1 hdel.2.1 hP hpar hsmooth hdel.2.2 hE' hdis (by rw [hres];exact htlo) (by rw [hres];exact hthi.trans hcap)
  refine ⟨S,hS.trans Finset.sdiff_subset,hg',hp',?_,hlo',hhi'⟩
  intro d hd
  by_cases ht:d∈T
  · exact Finset.mem_union_left _ (hT ht)
  · exact Finset.mem_union_right _ (hsupp (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hd).1,ht⟩,(Finset.mem_sdiff.mp hd).2⟩))
#print axioms safe_two_stage_mass_supported
end Erdos287

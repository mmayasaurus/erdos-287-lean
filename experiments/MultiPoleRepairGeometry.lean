import MultiPoleRepairData
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem mr_deleted_safe : ∀ d∈mrBad∪mrOmit,350<d ∧ d<1600 ∧
    (d-1∈lpA ∧ d-1∉mrBad∪mrOmit ∨ d-1∈mrRestore) ∧
    (d+1∈lpA ∧ d+1∉mrBad∪mrOmit ∨ d+1∈mrRestore) := by decide +kernel
theorem mr_geometry : compactGapSafe mrA 350 1600 := by
  obtain ⟨ha,hb,hg⟩:=lp_geometry
  have hkeep : ∀ n∈lpA,n∉mrBad∪mrOmit→n∈mrA := by
    intro n hn hd
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hn,hd⟩)
  have hneighbor : ∀ d∈mrBad∪mrOmit,d-1∈mrA ∧ d+1∈mrA := by
    intro d hd
    obtain ⟨_,_,hl,hu⟩:=mr_deleted_safe d hd
    constructor
    · rcases hl with ⟨h1,h2⟩|h
      · exact hkeep _ h1 h2
      · exact Finset.mem_union_right _ h
    · rcases hu with ⟨h1,h2⟩|h
      · exact hkeep _ h1 h2
      · exact Finset.mem_union_right _ h
  have hEnds : 350∉mrBad∪mrOmit ∧ 1600∉mrBad∪mrOmit := by decide +kernel
  refine ⟨hkeep _ ha hEnds.1,hkeep _ hb hEnds.2,?_⟩
  intro d hd hM
  rcases hg d hd hM with h|h
  · by_cases hdel:d∈mrBad∪mrOmit
    · exact Or.inr (hneighbor d hdel).2
    · exact Or.inl (hkeep d h hdel)
  · by_cases hdel:d+1∈mrBad∪mrOmit
    · have he:d+1-1=d:=by omega
      exact Or.inl (he ▸ (hneighbor (d+1) hdel).1)
    · exact Or.inr (hkeep (d+1) h hdel)
theorem mr_protected : ∀ d∈lpP,d∈safeEvenReserve lpP mrA 350 1600 := by
  have hdels : ∀ d∈lpP,d∉mrBad∪mrOmit ∧ d-1∉mrBad∪mrOmit ∧ d+1∉mrBad∪mrOmit := by decide +kernel
  intro d hd
  obtain ⟨hp,hl,hu,h0,h1,h2⟩:=Finset.mem_filter.mp (lp_protected d hd)
  obtain ⟨hd0,hd1,hd2⟩:=hdels d hd
  exact Finset.mem_filter.mpr ⟨hp,hl,hu,
    Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h0,hd0⟩),
    Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h1,hd1⟩),
    Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h2,hd2⟩)⟩
#print axioms mr_geometry
#print axioms mr_protected
end Erdos287

import LargePoleGridData
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem lp_geometry : compactGapSafe lpA 350 1600 := by
  have hH : ∀ n∈lpH,n+1∉lpH := by decide +kernel
  have ho : ∀ n∈lpO,n%2=0 ∧ n-1∉lpH ∧ n+1∉lpH := by decide +kernel
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro d hd hM
  by_cases hh:d∈lpH∪lpO
  · right
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    intro h'
    rcases Finset.mem_union.mp hh with h|h <;> rcases Finset.mem_union.mp h' with h'|h'
    · exact hH d h h'
    · have h1: d+1-1=d:=by omega
      exact (ho (d+1) h').2.1 (h1.symm ▸ h)
    · exact (ho d h).2.2 h'
    · have h1:=(ho d h).1
      have h2:=(ho (d+1) h').1
      omega
  · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hd,hM.le⟩,hh⟩)

theorem lp_sub : lpA⊆Finset.Icc 350 1600 := Finset.sdiff_subset
theorem lp_protected : ∀ d∈lpP,d∈safeEvenReserve lpP lpA 350 1600 := by
  have h:∀ d∈lpP,350 < d ∧ d < 1600 ∧ d∉lpH∪lpO ∧ d-1∉lpH∪lpO ∧ d+1∉lpH∪lpO := by decide +kernel
  intro d hd
  obtain ⟨hl,hu,h0,h1,h2⟩:=h d hd
  refine Finset.mem_filter.mpr ⟨hd,hl,hu,?_,?_,?_⟩
  · exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,h0⟩
  · exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,h1⟩
  · exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,h2⟩
#print axioms lp_geometry
#print axioms lp_protected
end Erdos287

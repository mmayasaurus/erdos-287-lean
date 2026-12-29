import AllPoleGridData
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem ap_geometry : compactGapSafe apA 150 730 := by
  have hH : ∀ n∈apH,n+1∉apH := by decide +kernel
  have ho : ∀ n∈apO,n%2=0 ∧ n-1∉apH ∧ n+1∉apH := by decide +kernel
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro d hd hM
  by_cases hh:d∈apH∪apO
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

theorem ap_sub : apA⊆Finset.Icc 150 730 := Finset.sdiff_subset
theorem ap_protected : ∀ d∈apP,d∈safeEvenReserve apP apA 150 730 := by
  have h:∀ d∈apP,150 < d ∧ d < 730 ∧ d∉apH∪apO ∧ d-1∉apH∪apO ∧ d+1∉apH∪apO := by decide +kernel
  intro d hd
  obtain ⟨hl,hu,h0,h1,h2⟩:=h d hd
  refine Finset.mem_filter.mpr ⟨hd,hl,hu,?_,?_,?_⟩
  · exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,h0⟩
  · exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,h1⟩
  · exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,h2⟩
#print axioms ap_geometry
#print axioms ap_protected
end Erdos287

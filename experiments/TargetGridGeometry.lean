import TargetGridData
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tg_geometry : compactGapSafe tgA 150 730 := by
  have hH : ∀ n∈tgH,n+1∉tgH := by decide +kernel
  have ho : ∀ n∈tgO,n%2=0 ∧ n-1∉tgH ∧ n+1∉tgH := by decide +kernel
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro d hd hM
  by_cases hh:d∈tgH∪tgO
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

theorem tg_sub : tgA⊆Finset.Icc 150 730 := Finset.sdiff_subset
theorem tg_protected : ∀ d∈tgP,d∈safeEvenReserve tgP tgA 150 730 := by
  have h:∀ d∈tgP,150 < d ∧ d < 730 ∧ d∉tgH∪tgO ∧ d-1∉tgH∪tgO ∧ d+1∉tgH∪tgO := by decide +kernel
  intro d hd
  obtain ⟨hl,hu,h0,h1,h2⟩:=h d hd
  refine Finset.mem_filter.mpr ⟨hd,hl,hu,?_,?_,?_⟩
  · exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,h0⟩
  · exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,h1⟩
  · exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,h2⟩
#print axioms tg_geometry
#print axioms tg_protected
end Erdos287

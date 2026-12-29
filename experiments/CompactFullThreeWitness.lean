import CompactFullThreeRows
open scoped BigOperators
namespace Erdos287.FreeLayerLift

theorem wider_initial_gap : compactGapSafe (Finset.Icc 350 2190) 350 2190 := by
  refine ⟨Finset.mem_Icc.mpr (by omega),Finset.mem_Icc.mpr (by omega),?_⟩
  intro d hd hm
  exact Or.inl (Finset.mem_Icc.mpr ⟨hd,by omega⟩)

theorem wider_unconditional_partial :
    ∃ S⊆Finset.Icc 350 2190,compactGapSafe S 350 2190 ∧
      ∀ p∈widerRows,(p:ℤ)^2∣∑ d∈S,((widerD/d:ℕ):ℤ) := by
  obtain ⟨T,hT,hg,hm⟩:=wider_full_repair (Finset.Icc 350 2190) (by rfl) wider_initial_gap
    (fun d hd=>by
      have h:=widerPool_inside d hd
      exact ⟨Finset.mem_Icc.mpr (by omega),Finset.mem_Icc.mpr (by omega)⟩)
  refine ⟨(Finset.Icc 350 2190\widerPool)∪T,?_,hg,hm⟩
  exact Finset.union_subset Finset.sdiff_subset (fun d hd=>by
    have h:=widerPool_inside d (hT hd)
    exact Finset.mem_Icc.mpr ⟨h.1.le,h.2.le⟩)
#print axioms wider_unconditional_partial
end Erdos287.FreeLayerLift

import CompactFourCofactorFixture
open scoped BigOperators
namespace Erdos287.FreeLayerLift
theorem four_cofactor_exists :
    ∃ S⊆Finset.Icc 1200 12000,compactGapSafe S 1200 12000 ∧
      ∀ p∈fourRowPrimes,(p:ℤ)^2∣∑ d∈S,((fourRowD/d:ℕ):ℤ) := by
  have hg:compactGapSafe (Finset.Icc 1200 12000) 1200 12000:=by
    refine ⟨Finset.mem_Icc.mpr (by omega),Finset.mem_Icc.mpr (by omega),?_⟩
    intro d hd hm
    exact Or.inl (Finset.mem_Icc.mpr ⟨hd,by omega⟩)
  obtain ⟨T,hT,hgT,hm⟩:=fourRowFull (Finset.Icc 1200 12000) (by rfl) hg
    (fun d hd=>by
      have h:=fourRowPool_inside d hd
      exact ⟨Finset.mem_Icc.mpr (by omega),Finset.mem_Icc.mpr (by omega)⟩)
  refine ⟨(Finset.Icc 1200 12000\fourRowPool)∪T,?_,hgT,hm⟩
  exact Finset.union_subset Finset.sdiff_subset (fun d hd=>by
    have h:=fourRowPool_inside d (hT hd)
    exact Finset.mem_Icc.mpr ⟨h.1.le,h.2.le⟩)
#print axioms four_cofactor_exists
end Erdos287.FreeLayerLift

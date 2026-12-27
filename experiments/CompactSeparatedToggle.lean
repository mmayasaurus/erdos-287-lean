import CompactProtectedGeometry
namespace Erdos287
theorem compact_gap_safe_separated_toggle (a M:ℕ) (S T:Finset ℕ)
    (hS:S⊆Finset.Icc a M) (hg:compactGapSafe S a M)
    (hsep:∀ d∈T,d+1∉T)
    (hT:∀ d∈T,a<d∧d<M∧d-1∈S∧d+1∈S):
    compactToggleSites S T⊆Finset.Icc a M∧compactGapSafe (compactToggleSites S T) a M := by
  classical
  have hsub:T⊆Finset.Icc a M:=by
    intro d hd
    exact Finset.mem_Icc.mpr ⟨(hT d hd).1.le,(hT d hd).2.1.le⟩
  have hkeep:∀ d∈S,d∉T→d∈compactToggleSites S T:=by
    intro d hd ht
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hd,ht⟩)
  refine ⟨Finset.union_subset (Finset.sdiff_subset.trans hS) (Finset.sdiff_subset.trans hsub),?_,?_,?_⟩
  · exact hkeep a hg.1 (fun hd=>lt_irrefl a (hT a hd).1)
  · exact hkeep M hg.2.1 (fun hd=>lt_irrefl M (hT M hd).2.1)
  · intro d hd hm
    by_cases h:d∈T
    · have hh:=hT d h
      exact Or.inr (hkeep (d+1) hh.2.2.2 (hsep d h))
    · by_cases h':d+1∈T
      · have hh:=hT (d+1) h'
        have he:d+1-1=d:=by omega
        exact Or.inl (hkeep d (he ▸ hh.2.2.1) h)
      · exact (hg.2.2 d hd hm).imp (fun hd'=>hkeep d hd' h) (fun hd'=>hkeep (d+1) hd' h')


#print axioms compact_gap_safe_separated_toggle
end Erdos287

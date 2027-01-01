import ChenFrozenDemandResidual
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- If frozen sites have no adjacent pair, and neither endpoint
is frozen, their forced-neighbor reduction preserves the gap
predicate exactly. Only edges internal to the free sites remain. -/
theorem frozen_demand_gap_exact (U F R:Finset ℕ) (a M:ℕ)
    (hU:U=Finset.Icc a M) (hF:F⊆U)
    (hi:∀ n∈F,n+1∉F) (ha:a∈U\F) (hM:M∈U\F)
    (hR:R⊆(U\F)\crossEndpointDemand F (U\F) ∅ a M):
    let V:=U\F
    let D:=crossEndpointDemand F V ∅ a M
    gapSafe (D∪R) a M ↔ rowGapSafe V (D∪R) := by
  dsimp only
  let V:=U\F
  let D:=crossEndpointDemand F V ∅ a M
  have hD:D⊆V:=by
    intro n hn
    rcases Finset.mem_union.mp hn with h|h
    · exact (Finset.mem_filter.mp h).1
    · exact (Finset.mem_inter.mp h).1
  have hVR:D∪R⊆V:=Finset.union_subset hD (hR.trans Finset.sdiff_subset)
  have hd:Disjoint F V:=Finset.disjoint_left.mpr (fun n hn hv=>(Finset.mem_sdiff.mp hv).2 hn)
  have hc:F∪V=Finset.Icc a M:=by
    rw [←hU]
    ext n
    simp only [V,Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro (h|⟨h,_⟩)
      · exact hF h
      · exact h
    · intro h
      by_cases hf:n∈F
      · exact Or.inl hf
      · exact Or.inr ⟨h,hf⟩
  have hlocal:rowGapSafe F ∅:=by
    intro n hn hn'
    exact False.elim (hi n hn hn')
  have hca:a∈D:=Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨ha,by simp⟩)
  have hcM:M∈D:=Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hM,by simp⟩)
  have hdem:crossDemand F V ∅⊆D∪R:=Finset.subset_union_left.trans Finset.subset_union_left
  have he:=row_gap_cross_demand_exact F V ∅ (D∪R) a M hd hc (Finset.empty_subset _) hVR
  rw [Finset.empty_union] at he
  change gapSafe (D∪R) a M ↔ rowGapSafe V (D∪R)
  rw [he]
  constructor
  · exact fun h=>h.2.2.2.1
  · exact fun h=>⟨Finset.mem_union_left _ hca,Finset.mem_union_left _ hcM,hlocal,h,hdem⟩
#print axioms frozen_demand_gap_exact
end
end Erdos287

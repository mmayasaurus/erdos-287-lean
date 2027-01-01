import ChenCrossDemandResidualPrune
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- If the complement's required mass is outside the exact residual
range, the first-row choice is impossible. The lower and upper
bounds hold on any scale and for every nonnegative weight. -/
theorem cross_endpoint_demand_residual_bounds (U V A B:Finset ℕ) (w:ℕ→ℚ) (z:ℚ) (a M:ℕ)
    (hd:Disjoint U V) (hcover:U∪V=Finset.Icc a M)
    (hA:A⊆U) (hB:B⊆V) (hg:gapSafe (A∪B) a M)
    (hs:∑ n∈A∪B,w n=z) (hw:∀ n∈V,0≤w n):
    0≤z-(∑ n∈A,w n)-∑ n∈crossEndpointDemand U V A a M,w n ∧
    z-(∑ n∈A,w n)-∑ n∈crossEndpointDemand U V A a M,w n≤
      ∑ n∈V\crossEndpointDemand U V A a M,w n := by
  obtain ⟨R,hR⟩:=cross_endpoint_demand_residual U V A B w z a M hd hcover hA hB hg hs
  obtain ⟨hsub,hmass⟩:=Finset.mem_filter.mp hR
  have hRV:=Finset.mem_powerset.mp hsub
  rw [←hmass]
  constructor
  · exact Finset.sum_nonneg (fun n hn=>hw n (Finset.mem_sdiff.mp (hRV hn)).1)
  · exact Finset.sum_le_sum_of_subset_of_nonneg hRV (fun n hn _=>hw n (Finset.mem_sdiff.mp hn).1)

#print axioms cross_endpoint_demand_residual_bounds
end
end Erdos287

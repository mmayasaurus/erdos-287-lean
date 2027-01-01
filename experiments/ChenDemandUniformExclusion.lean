import ChenDemandResidualUpper
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- A certificate needs only check the possible first-row patterns.
If each locally gap-safe, arithmetically allowed choice leaves an
empty demanded residual fiber then the whole interval is excluded. -/
theorem cross_residual_uniform_exclusion (U V:Finset ℕ) (w:ℕ→ℚ) (z:ℚ) (a M:ℕ)
    (hd:Disjoint U V) (hc:U∪V=Finset.Icc a M) (P:Finset ℕ→Prop)
    (hP:∀ S⊆U∪V,gapSafe S a M→(∑ n∈S,w n)=z→P (S∩U))
    (hcut:∀ A⊆U,rowGapSafe U A→P A→
      ¬(reciprocalMassFiber (V\crossEndpointDemand U V A a M) w
        (z-(∑ n∈A,w n)-∑ n∈crossEndpointDemand U V A a M,w n)).Nonempty):
    ∀ S⊆Finset.Icc a M,gapSafe S a M→(∑ n∈S,w n)=z→False:=by
  intro S hS hg hs
  have hSU:S⊆U∪V:=by rwa [hc]
  have hp:S∩U∪S∩V=S:=by
    ext n
    simp only [Finset.mem_union,Finset.mem_inter]
    constructor
    · tauto
    · intro hn
      have hh:=Finset.mem_union.mp (hSU hn)
      tauto
  have hgap:gapSafe (S∩U∪S∩V) a M:=by rwa [hp]
  have hsum:∑ n∈S∩U∪S∩V,w n=z:=by rwa [hp]
  have hrow:rowGapSafe U (S∩U):=
    ((row_gap_cross_demand_exact U V (S∩U) (S∩V) a M hd hc Finset.inter_subset_right Finset.inter_subset_right).mp hgap).2.2.1
  exact hcut _ Finset.inter_subset_right hrow (hP S hSU hg hs)
    (cross_endpoint_demand_residual U V (S∩U) (S∩V) w z a M hd hc Finset.inter_subset_right Finset.inter_subset_right hgap hsum)

#print axioms cross_residual_uniform_exclusion
end
end Erdos287

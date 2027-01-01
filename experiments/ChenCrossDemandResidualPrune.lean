import ChenForcedResidualFiber
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Arithmetic pruning with the exact neighbor demand incurred by
one row, and both endpoints if they belong to the other row. -/
def crossEndpointDemand (U V A:Finset ℕ) (a M:ℕ):Finset ℕ :=
  crossDemand U V A ∪ (V ∩ {a,M})

theorem cross_endpoint_demand_subset (U V A B:Finset ℕ) (a M:ℕ)
    (hd:Disjoint U V) (hcover:U∪V=Finset.Icc a M)
    (hA:A⊆U) (hB:B⊆V) (hg:gapSafe (A∪B) a M):
    crossEndpointDemand U V A a M⊆B:=by
  have h:=(row_gap_cross_demand_exact U V A B a M hd hcover hA hB).mp hg
  intro n hn
  rcases Finset.mem_union.mp hn with hn|hn
  · exact h.2.2.2.2 hn
  · obtain ⟨hv,he⟩:=Finset.mem_inter.mp hn
    have hs:n∈A∪B:=by
      simp only [Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl
      · exact hg.1
      · exact hg.2.1
    exact (Finset.mem_union.mp hs).resolve_left (fun ha=>Finset.disjoint_left.mp hd (hA ha) hv)

theorem cross_endpoint_demand_residual (U V A B:Finset ℕ) (w:ℕ→ℚ) (z:ℚ) (a M:ℕ)
    (hd:Disjoint U V) (hcover:U∪V=Finset.Icc a M)
    (hA:A⊆U) (hB:B⊆V) (hg:gapSafe (A∪B) a M)
    (hs:∑ n∈A∪B,w n=z):
    (reciprocalMassFiber (V\crossEndpointDemand U V A a M) w
      (z-(∑ n∈A,w n)-∑ n∈crossEndpointDemand U V A a M,w n)).Nonempty := by
  let D:=crossEndpointDemand U V A a M
  have hD:D⊆V:=by
    intro n hn
    rcases Finset.mem_union.mp hn with hn|hn
    · exact (Finset.mem_filter.mp hn).1
    · exact (Finset.mem_inter.mp hn).1
  have hDB:D⊆B:=cross_endpoint_demand_subset U V A B a M hd hcover hA hB hg
  have hb:∑ n∈B,w n=z-∑ n∈A,w n:=by
    rw [Finset.sum_union (hd.mono hA hB)] at hs
    linarith
  have hmem:B∈(reciprocalMassFiber V w (z-∑ n∈A,w n)).filter (fun B=>D⊆B):=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB,hb⟩,hDB⟩
  rw [forced_residual_fiber V D w _ hD] at hmem
  obtain ⟨R,hR,_⟩:=Finset.mem_image.mp hmem
  exact ⟨R,hR⟩

theorem cross_endpoint_demand_mass_le (U V A B:Finset ℕ) (w:ℕ→ℚ) (z:ℚ) (a M:ℕ)
    (hd:Disjoint U V) (hcover:U∪V=Finset.Icc a M)
    (hA:A⊆U) (hB:B⊆V) (hg:gapSafe (A∪B) a M)
    (hs:∑ n∈A∪B,w n=z) (hw:∀ n∈V,0≤w n):
    (∑ n∈A,w n)+(∑ n∈crossEndpointDemand U V A a M,w n)≤z := by
  obtain ⟨R,hR⟩:=cross_endpoint_demand_residual U V A B w z a M hd hcover hA hB hg hs
  obtain ⟨hsub,hmass⟩:=Finset.mem_filter.mp hR
  have hnon:0≤∑ n∈R,w n:=Finset.sum_nonneg (fun n hn=>hw n (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hsub hn)).1)
  linarith

#print axioms cross_endpoint_demand_subset
#print axioms cross_endpoint_demand_residual
#print axioms cross_endpoint_demand_mass_le
end
end Erdos287

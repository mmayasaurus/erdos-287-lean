import ChenFrozenDemandExact
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Exact equivalence of a frozen integral target with the
smaller residual fiber, retaining only free-site gap edges. -/
theorem xing_frozen_exact_fiber_nonempty (F:Finset ℕ) (a M K H:ℕ) (z:ℚ)
    (ha:0<a) (hF:F⊆Finset.Icc a M)
    (hFactor:∀ n∈F,∃ p e:ℕ,p.Prime∧0<e∧M/p^e≤H∧0<H∧7*(H:ℝ)<Real.log (p:ℝ)∧¬p^e∣K∧p^e∣n)
    (hz:z.den∣K) (hi:∀ n∈F,n+1∉F) (haF:a∈Finset.Icc a M\F) (hMF:M∈Finset.Icc a M\F):
    let I:=Finset.Icc a M
    let V:=I\F
    let D:=crossEndpointDemand F V ∅ a M
    ((reciprocalMassFiber I (fun n=>(1:ℚ)/n) z).filter (fun S=>gapSafe S a M)).Nonempty ↔
    ((reciprocalMassFiber (V\D) (fun n=>(1:ℚ)/n) (z-∑ n∈D,(1:ℚ)/n)).filter
      (fun R=>rowGapSafe V (D∪R))).Nonempty := by
  dsimp only
  let I:=Finset.Icc a M
  let V:=I\F
  let D:=crossEndpointDemand F V ∅ a M
  let w:=fun n:ℕ=>(1:ℚ)/n
  have hI:∀ n∈I,0<n∧n≤M:=by
    intro n hn
    have h:=Finset.mem_Icc.mp hn
    omega
  have hD:D⊆V:=by
    intro n hn
    rcases Finset.mem_union.mp hn with h|h
    · exact (Finset.mem_filter.mp h).1
    · exact (Finset.mem_inter.mp h).1
  have hdis:Disjoint F V:=Finset.disjoint_left.mpr (fun n hn hv=>(Finset.mem_sdiff.mp hv).2 hn)
  have hcover:F∪V=I:=by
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
  change ((reciprocalMassFiber I w z).filter (fun S=>gapSafe S a M)).Nonempty ↔
    ((reciprocalMassFiber (V\D) w (z-∑ n∈D,w n)).filter (fun R=>rowGapSafe V (D∪R))).Nonempty
  rw [xing_global_log_fiber_strip I F M K H z hI hF hFactor hz]
  constructor
  · rintro ⟨S,hS⟩
    obtain ⟨hm,hg⟩:=Finset.mem_filter.mp hS
    have hSV:S⊆V:=Finset.mem_powerset.mp (Finset.mem_filter.mp hm).1
    have hg':gapSafe (∅∪S) a M:=by simpa using hg
    have hDS:D⊆S:=cross_endpoint_demand_subset F V ∅ S a M hdis hcover (Finset.empty_subset _) hSV hg'
    have hmem:S∈(reciprocalMassFiber V w z).filter (fun B=>D⊆B):=Finset.mem_filter.mpr ⟨hm,hDS⟩
    rw [forced_residual_fiber V D w z hD] at hmem
    obtain ⟨R,hR,rfl⟩:=Finset.mem_image.mp hmem
    have hRS:=Finset.mem_powerset.mp (Finset.mem_filter.mp hR).1
    refine ⟨R,Finset.mem_filter.mpr ⟨hR,?_⟩⟩
    exact (frozen_demand_gap_exact I F R a M rfl hF hi haF hMF hRS).mp hg
  · rintro ⟨R,hR⟩
    obtain ⟨hm,hg⟩:=Finset.mem_filter.mp hR
    have hRS:=Finset.mem_powerset.mp (Finset.mem_filter.mp hm).1
    have hmem:D∪R∈(reciprocalMassFiber V w z).filter (fun B=>D⊆B):=by
      rw [forced_residual_fiber V D w z hD]
      exact Finset.mem_image.mpr ⟨R,hm,rfl⟩
    exact ⟨D∪R,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hmem).1,
      (frozen_demand_gap_exact I F R a M rfl hF hi haF hMF hRS).mpr hg⟩⟩
#print axioms xing_frozen_exact_fiber_nonempty
end
end Erdos287

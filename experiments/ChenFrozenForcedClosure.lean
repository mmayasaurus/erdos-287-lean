import ChenResidualUniqueCarrier
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- The frozen-row reduction can force additional sites not
adjacent to any frozen denominator. A unique carrier of an
uncancelled residual prime power joins the demanded set. -/
theorem frozen_residual_unique_carrier_forced (F S:Finset ℕ) (a M K H:ℕ) (z:ℚ) (p e n:ℕ)
    (ha:0<a) (hF:F⊆Finset.Icc a M) (hS:S⊆Finset.Icc a M)
    (hFactor:∀ k∈F,∃ q f:ℕ,q.Prime∧0<f∧M/q^f≤H∧0<H∧7*(H:ℝ)<Real.log (q:ℝ)∧¬q^f∣K∧q^f∣k)
    (hz:z.den∣K) (hg:gapSafe S a M) (hs:∑ k∈S,(1:ℚ)/k=z)
    (hp:p.Prime) (he:0<e)
    (hneed:p^e∣(z-∑ k∈crossEndpointDemand F (Finset.Icc a M\F) ∅ a M,(1:ℚ)/k).den)
    (huniq:∀ k∈(Finset.Icc a M\F)\crossEndpointDemand F (Finset.Icc a M\F) ∅ a M,p^e∣k→k=n):
    n∈S := by
  let I:=Finset.Icc a M
  let V:=I\F
  let D:=crossEndpointDemand F V ∅ a M
  have hI:∀ k∈I,0<k∧k≤M:=by
    intro k hk
    have h:=Finset.mem_Icc.mp hk
    omega
  have hmem:S∈reciprocalMassFiber I (fun k=>(1:ℚ)/k) z:=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS,hs⟩
  rw [xing_global_log_fiber_strip I F M K H z hI hF hFactor hz] at hmem
  have hSV:S⊆V:=Finset.mem_powerset.mp (Finset.mem_filter.mp hmem).1
  have hd:Disjoint F V:=Finset.disjoint_left.mpr (fun k hk hv=>(Finset.mem_sdiff.mp hv).2 hk)
  have hc:F∪V=I:=by
    ext k
    simp only [V,Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro (h|⟨h,_⟩)
      · exact hF h
      · exact h
    · intro h
      by_cases hf:k∈F
      · exact Or.inl hf
      · exact Or.inr ⟨h,hf⟩
  have hg':gapSafe (∅∪S) a M:=by simpa using hg
  have hDS:D⊆S:=cross_endpoint_demand_subset F V ∅ S a M hd hc (Finset.empty_subset _) hSV hg'
  have h:=demanded_unique_carrier_forced V D S z p e n hSV
    (fun k hk=>(hI k (Finset.mem_sdiff.mp hk).1).1) hDS hs hp he hneed huniq
  exact (Finset.mem_sdiff.mp h).1
#print axioms frozen_residual_unique_carrier_forced
end
end Erdos287

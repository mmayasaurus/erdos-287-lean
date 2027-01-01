import ChenDemandUniformExclusion
import ChenGlobalLogFiberStrip
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- All logarithmic-height frozen sites can be deleted at once;
the gap rule forces their neighbors and the endpoints. Every
integral target is therefore an exact residual fiber on the
remaining free sites, after subtracting the forced mass. -/
theorem xing_frozen_demand_residual (F S:Finset ℕ) (a M K H:ℕ) (z:ℚ)
    (ha:0<a) (hF:F⊆Finset.Icc a M) (hS:S⊆Finset.Icc a M)
    (hFactor:∀ n∈F,∃ p e:ℕ,p.Prime∧0<e∧M/p^e≤H∧0<H∧7*(H:ℝ)<Real.log (p:ℝ)∧¬p^e∣K∧p^e∣n)
    (hz:z.den∣K) (hg:gapSafe S a M) (hs:∑ n∈S,(1:ℚ)/n=z):
    let V:=Finset.Icc a M\F
    let D:=crossEndpointDemand F V ∅ a M
    (reciprocalMassFiber (V\D) (fun n=>(1:ℚ)/n) (z-∑ n∈D,(1:ℚ)/n)).Nonempty := by
  let I:=Finset.Icc a M
  let V:=I\F
  have hI:∀ n∈I,0<n∧n≤M:=by
    intro n hn
    have h:=Finset.mem_Icc.mp hn
    omega
  have hmem:S∈reciprocalMassFiber I (fun n=>(1:ℚ)/n) z:=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS,hs⟩
  rw [xing_global_log_fiber_strip I F M K H z hI hF hFactor hz] at hmem
  have hSV:S⊆V:=Finset.mem_powerset.mp (Finset.mem_filter.mp hmem).1
  have hd:Disjoint F V:=by
    apply Finset.disjoint_left.mpr
    intro n hn hnv
    exact (Finset.mem_sdiff.mp hnv).2 hn
  have hc:F∪V=I:=by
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
  have hg':gapSafe (∅∪S) a M:=by simpa using hg
  have hs':∑ n∈∅∪S,(1:ℚ)/n=z:=by simpa using hs
  have h:=cross_endpoint_demand_residual F V ∅ S (fun n=>(1:ℚ)/n) z a M hd hc (Finset.empty_subset _) hSV hg' hs'
  simpa using h
#print axioms xing_frozen_demand_residual
end
end Erdos287

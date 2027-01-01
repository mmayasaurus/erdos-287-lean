import ChenFrozenDemandResidual
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- A necessary two-sided weighted bound after deleting every
arithmetically frozen site and forcing all its neighbors. -/
theorem xing_frozen_demand_mass_bounds (F S:Finset ℕ) (a M K H:ℕ) (z:ℚ)
    (ha:0<a) (hF:F⊆Finset.Icc a M) (hS:S⊆Finset.Icc a M)
    (hFactor:∀ n∈F,∃ p e:ℕ,p.Prime∧0<e∧M/p^e≤H∧0<H∧7*(H:ℝ)<Real.log (p:ℝ)∧¬p^e∣K∧p^e∣n)
    (hz:z.den∣K) (hg:gapSafe S a M) (hs:∑ n∈S,(1:ℚ)/n=z):
    let V:=Finset.Icc a M\F
    let D:=crossEndpointDemand F V ∅ a M
    (∑ n∈D,(1:ℚ)/n)≤z ∧ z≤∑ n∈V,(1:ℚ)/n := by
  dsimp only
  let V:=Finset.Icc a M\F
  let D:=crossEndpointDemand F V ∅ a M
  have hD:D⊆V:=by
    intro n hn
    rcases Finset.mem_union.mp hn with h|h
    · exact (Finset.mem_filter.mp h).1
    · exact (Finset.mem_inter.mp h).1
  obtain ⟨R,hR⟩:=xing_frozen_demand_residual F S a M K H z ha hF hS hFactor hz hg hs
  change R∈reciprocalMassFiber (V\D) (fun n=>(1:ℚ)/n) (z-∑ n∈D,(1:ℚ)/n) at hR
  obtain ⟨hsub,hmass⟩:=Finset.mem_filter.mp hR
  have hr:=Finset.mem_powerset.mp hsub
  have hn:0≤∑ n∈R,(1:ℚ)/n:=Finset.sum_nonneg (fun n _=>by positivity)
  have hu:(∑ n∈R,(1:ℚ)/n)≤∑ n∈V\D,(1:ℚ)/n:=
    Finset.sum_le_sum_of_subset_of_nonneg hr (fun n _ _=>by positivity)
  have he:=Finset.sum_sdiff (f:=fun n:ℕ=>(1:ℚ)/n) hD
  change (∑ n∈D,(1:ℚ)/n)≤z ∧ z≤∑ n∈V,(1:ℚ)/n
  constructor <;> linarith
#print axioms xing_frozen_demand_mass_bounds
end
end Erdos287

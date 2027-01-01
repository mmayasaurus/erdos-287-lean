import ChenFrozenExactFiber
import ChenForcedGridObstruction
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Arithmetic-only necessary condition for the mandatory
neighbors of an arbitrary collection of frozen rows. The
remaining free grid must support their exact complement. -/
theorem xing_frozen_demand_grid (F S:Finset ℕ) (a M K H:ℕ) (z:ℚ)
    (ha:0<a) (hF:F⊆Finset.Icc a M) (hS:S⊆Finset.Icc a M)
    (hFactor:∀ n∈F,∃ p e:ℕ,p.Prime∧0<e∧M/p^e≤H∧0<H∧7*(H:ℝ)<Real.log (p:ℝ)∧¬p^e∣K∧p^e∣n)
    (hz:z.den∣K) (hg:gapSafe S a M) (hs:∑ n∈S,(1:ℚ)/n=z):
    let V:=Finset.Icc a M\F
    let D:=crossEndpointDemand F V ∅ a M
    (z-∑ n∈D,(1:ℚ)/n).den∣(V\D).lcm id := by
  dsimp only
  let V:=Finset.Icc a M\F
  let D:=crossEndpointDemand F V ∅ a M
  obtain ⟨R,hR⟩:=xing_frozen_demand_residual F S a M K H z ha hF hS hFactor hz hg hs
  change R∈reciprocalMassFiber (V\D) (fun n=>(1:ℚ)/n) (z-∑ n∈D,(1:ℚ)/n) at hR
  obtain ⟨hsub,hmass⟩:=Finset.mem_filter.mp hR
  have hr:=Finset.mem_powerset.mp hsub
  change (z-∑ n∈D,(1:ℚ)/n).den∣(V\D).lcm id
  rw [←hmass]
  apply CompactPole.sum_den_dvd_common
  intro n hn
  have hv:n∈V:=(Finset.mem_sdiff.mp (hr hn)).1
  have hn0:0<n:=ha.trans_le (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hv).1).1
  rw [one_div,Rat.inv_natCast_den_of_pos hn0]
  exact Finset.dvd_lcm (hr hn)

#print axioms xing_frozen_demand_grid
end
end Erdos287

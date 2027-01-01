import ChenFrozenGridObstruction
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- If the forced residual needs a prime-power factor, the free
sites must retain a corresponding carrier. This is an exact
arithmetic propagation rule, even after deleting frozen rows. -/
theorem frozen_residual_prime_carrier (F S:Finset ℕ) (a M K H:ℕ) (z:ℚ) (p e:ℕ)
    (ha:0<a) (hF:F⊆Finset.Icc a M) (hS:S⊆Finset.Icc a M)
    (hFactor:∀ n∈F,∃ q f:ℕ,q.Prime∧0<f∧M/q^f≤H∧0<H∧7*(H:ℝ)<Real.log (q:ℝ)∧¬q^f∣K∧q^f∣n)
    (hz:z.den∣K) (hg:gapSafe S a M) (hs:∑ n∈S,(1:ℚ)/n=z)
    (hp:p.Prime) (he:0<e)
    (hneed:p^e∣(z-∑ n∈crossEndpointDemand F (Finset.Icc a M\F) ∅ a M,(1:ℚ)/n).den):
    ∃ n∈(Finset.Icc a M\F)\crossEndpointDemand F (Finset.Icc a M\F) ∅ a M,p^e∣n := by
  let V:=Finset.Icc a M\F
  let D:=crossEndpointDemand F V ∅ a M
  let R:=V\D
  have h:=xing_frozen_demand_grid F S a M K H z ha hF hS hFactor hz hg hs
  change (z-∑ n∈D,(1:ℚ)/n).den∣R.lcm id at h
  have hn:∀ n∈R,0<n:=by
    intro n hn
    exact ha.trans_le (Finset.mem_Icc.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hn).1).1).1
  exact CompactPole.prime_power_lcm_carrier R p e hp he hn (hneed.trans h)

#print axioms frozen_residual_prime_carrier
end
end Erdos287

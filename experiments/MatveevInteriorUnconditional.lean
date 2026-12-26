import Matveev.Consequences
import MatveevInteriorConditional
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000

/-- The published rational Matveev theorem discharges the last
analytic hypothesis, with an identical explicit constant. -/
theorem four_base_lower_bound_matveev : FourBaseLowerBound := by
  intro a ha b h
  simpa [fourBaseConstant,Matveev.Crat] using Matveev.matveev_rat' a ha b h

/-- At large scales, away from a small exceptional endpoint
pool and the two mass boundaries, there are near-solutions
with arbitrarily small error passing a growing collection of
full-precision prime tests. This is NOT a solution of #287. -/
theorem eventually_interior_near_solution (c:ℝ) (hc:0<c) (hc1:c≤1) :
    ∀ᶠ r:ℕ in atTop,
    ∃ P:Finset ℕ,P.card=r ∧ (∀ p∈P,p.Prime ∧ p≤r^2) ∧
      ∀ a M:ℕ,0<a→2*a<M→2^(4*r)≤M→M<2^(4*(r+1))→
      c*(M:ℝ)≤a→
      1+c≤Real.log (M:ℝ)-Real.log (a:ℝ)→
      Real.log (M:ℝ)-Real.log (a:ℝ)≤2-2*c→
      let B:=4*(r^2+2*r+1)
      let L:=4*(r+1)
      a∉highPowerProductPool P B L → M∉highPowerProductPool P B L →
      ∃ S⊆Finset.Icc a M,gapSafe S a M ∧
        (∀ p∈P,p^Nat.log p M∣∑ n∈S,Nat.lcmUpto M/n) ∧
        |(∑ d∈S,(1:ℚ)/d)-1|≤((r*Nat.log 2 M+1:ℕ):ℚ)/a ∧
        ((r*Nat.log 2 M+1:ℕ):ℝ)/a<c :=
  eventually_interior_four_base four_base_lower_bound_matveev c hc hc1
#print axioms Matveev.matveev_rat'
#print axioms four_base_lower_bound_matveev
#print axioms eventually_interior_near_solution
end Erdos287

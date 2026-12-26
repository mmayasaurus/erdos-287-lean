import FourBaseMatveevSpecialization
import InteriorTopBound
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

theorem eventually_interior_four_base (hbound:FourBaseLowerBound) (c:ℝ) (hc:0<c) (hc1:c≤1) :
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
  eventually_interior_top_bound (four_base_top_power_bound hbound) c hc hc1
#print axioms eventually_interior_four_base
end Erdos287

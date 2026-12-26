import MatveevInteriorUnconditional
import TopEndpointPairBudget
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000

/-- The set of exceptional endpoint pairs has a vanishing
upper proportion in the enclosing square. Outside it, all
interior pairs of the scale band admit the stated near-solutions. -/
theorem eventually_interior_near_solution_density (c ε:ℝ) (hc:0<c) (hc1:c≤1) (hε:0<ε) :
    ∀ᶠ r:ℕ in atTop,
    ∃ P:Finset ℕ,P.card=r ∧ (∀ p∈P,p.Prime ∧ p≤r^2) ∧
      let B:=4*(r^2+2*r+1)
      let L:=4*(r+1)
      let E:=highPowerProductPool P B L
      (∀ X:ℕ,2^(4*r)≤X→((badEndpointPairs E X).card:ℝ)<ε*(X:ℝ)^2) ∧
      ∀ a M:ℕ,0<a→2*a<M→2^(4*r)≤M→M<2^(4*(r+1))→
      c*(M:ℝ)≤a→
      1+c≤Real.log (M:ℝ)-Real.log (a:ℝ)→
      Real.log (M:ℝ)-Real.log (a:ℝ)≤2-2*c→
      a∉E → M∉E →
      ∃ S⊆Finset.Icc a M,gapSafe S a M ∧
        (∀ p∈P,p^Nat.log p M∣∑ n∈S,Nat.lcmUpto M/n) ∧
        |(∑ d∈S,(1:ℚ)/d)-1|≤((r*Nat.log 2 M+1:ℕ):ℚ)/a ∧
        ((r*Nat.log 2 M+1:ℕ):ℝ)/a<c := by
  filter_upwards [eventually_interior_near_solution c hc hc1,eventually_band_exception_count ε hε] with r hP hE
  obtain ⟨P,hPc,hprime,hfinish⟩:=hP
  exact ⟨P,hPc,hprime,hE P hPc,hfinish⟩
#print axioms eventually_interior_near_solution_density
end Erdos287

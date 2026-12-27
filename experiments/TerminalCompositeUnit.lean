import CompositeCofactorCoverage
open Filter
open scoped BigOperators Topology
namespace Erdos287

/-- The composite-residue hypothesis in the conditional terminal-unit
step theorem is automatic at the same asymptotic scale. -/
theorem eventually_terminal_unit_given_prime_count (t d:ℕ) (ht:0<t):
    ∀ᶠ k:ℕ in atTop,∀ M B:ℕ,M<2^(B+1)→B<t*(k+1)→
      ∀ p H:ℕ,p.Prime→p≤M→H<p→2^k≤H→343≤H→32*d≤H→
      ∀ a:ℕ,0<a→2*a≤H+1→
      ∀ Q:Finset ℕ,Q⊆Finset.Icc a H→(∀ q∈Q,q.Prime)→p<Q.card.choose d→
      integerDifferenceStep (normalizedNumeratorMenu (Finset.Icc a H)
        (fun j=>(((Finset.Icc a H).lcm id)/j:ℕ)) 0 p) 0=1 := by
  filter_upwards [terminal_step_unit_assuming_composite t ht d,eventually_composite_cleared_targets t d ht] with k hu hc
  intro M B hM hB p H hp hpm hpH hk hH hdH a ha hh Q hQsub hQ hcount
  apply hu M B hM hB p H hp hpm hpH hk hH hdH a ha hh Q hQsub hQ hcount
  intro q hq hqK hqC b
  apply hc M B hM hB p H hp hpm hpH hk (by omega) (Finset.Icc a H) _ _ q hq hqK hqC b
  · intro j hj
    have h:=Finset.mem_Icc.mp hj
    omega
  · rw [Nat.card_Icc]
    omega
#print axioms eventually_terminal_unit_given_prime_count
end Erdos287

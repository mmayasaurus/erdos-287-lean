import CompositeIntegerStep
open scoped BigOperators
namespace Erdos287

/-- Once the step is bounded by a polynomial-size difference, it
suffices to rule out primes up to that bound. -/
theorem integer_step_unit_of_prime_avoidance (m:Finset ℤ) (r:ℤ) (K:ℕ)
    (hpos:0 < integerDifferenceStep m r) (hK:integerDifferenceStep m r≤K)
    (h:∀ q:ℕ,q.Prime→q≤K→¬q∣integerDifferenceStep m r) :
    integerDifferenceStep m r=1 := by
  by_contra hne
  obtain ⟨q,hq,hd⟩:=Nat.exists_prime_and_dvd hne
  exact h q hq ((Nat.le_of_dvd hpos hd).trans hK) hd

theorem normalized_menu_unit_step (J:Finset ℕ) (w:ℕ→ℤ) (F:ℤ) (p:ℕ) (r:ℤ) (K:ℕ)
    (hp:0<p) (hpos:0 < integerDifferenceStep (normalizedNumeratorMenu J w F p) r)
    (hK:integerDifferenceStep (normalizedNumeratorMenu J w F p) r≤K)
    (hcover:∀ q:ℕ,q.Prime→q≤K→∀ a:ZMod (p*q),∃ A⊆J,∑ j∈A,(w j:ZMod (p*q))=a) :
    integerDifferenceStep (normalizedNumeratorMenu J w F p) r=1 := by
  apply integer_step_unit_of_prime_avoidance _ _ K hpos hK
  intro q hq hqK
  exact composite_coverage_avoids_step_prime J w F p q hp hq.one_lt r (hcover q hq hqK)

#print axioms integer_step_unit_of_prime_avoidance
#print axioms normalized_menu_unit_step
end Erdos287

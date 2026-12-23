module
public import EndpointPrimeRecurrence
@[expose] public section
namespace Erdos287
/-- If two distinct prime power factors of M are so large that their product
is at least M, they cannot recur in one earlier denominator. -/
theorem distinct_large_factor_recurrences (xs : List Nat) (M p q e f : Nat)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (he : 0 < e) (hf : 0 < f)
    (hM : 0 < M) (hprev : ∀ d ∈ xs, 0 < d ∧ d < M)
    (hs : unitSum (xs++[M]) = 1)
    (hdp : p^e ∣ M) (hdq : q^f ∣ M) (hlarge : M ≤ p^e*q^f) :
    ∃ a ∈ xs, ∃ b ∈ xs, a ≠ b ∧ p^e ∣ a ∧ q^f ∣ b := by
  obtain ⟨a,ha,hpa,_⟩ := terminal_prime_power_recurs xs M p e hp he hM hprev hs hdp
  obtain ⟨b,hb,hqb,_⟩ := terminal_prime_power_recurs xs M q f hq hf hM hprev hs hdq
  refine ⟨a,ha,b,hb,?_,hpa,hqb⟩
  intro h
  subst b
  have hcop : (p^e).Coprime (q^f) := (Nat.coprime_primes hp hq).mpr hne |>.pow _ _
  have hdiv := hcop.mul_dvd_of_dvd_of_dvd hpa hqb
  have hle := Nat.le_of_dvd (hprev a ha).1 hdiv
  have hlt := (hprev a ha).2
  omega
#print axioms distinct_large_factor_recurrences
end Erdos287

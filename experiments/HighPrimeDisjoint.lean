import HighCongruenceReduction
open scoped BigOperators
/-- Above the square-root cutoff each denominator can carry at most
one prime-power stratum from distinct primes. -/
theorem high_prime_power_disjoint (M n p q e f : ℕ)
    (hn : 0<n) (hnM : n≤M) (hp : p.Prime) (hq : q.Prime) (hpq : p≠q)
    (hpe : M<(p^e)*(p^e)) (hqf : M<(q^f)*(q^f))
    (hdp : p^e∣n) (hdq : q^f∣n) : False := by
  have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hcp : Nat.Coprime (p^e) (q^f) := (hc.pow_left e).pow_right f
  have hmul : p^e*q^f∣n := hcp.mul_dvd_of_dvd_of_dvd hdp hdq
  have hle := (Nat.le_of_dvd hn hmul).trans hnM
  rcases le_total (p^e) (q^f) with h|h
  · have hh := Nat.mul_le_mul_left (p^e) h
    omega
  · have hh := Nat.mul_le_mul_right (q^f) h
    omega
#print axioms high_prime_power_disjoint

/-- The active supports of distinct high prime-power congruence
rows are disjoint, provided the carrier modulus exceeds sqrt(M).
The exact row support formula comes from the universal LCM valuation. -/
theorem high_row_disjoint (S : Finset ℕ) (D M p q ep eq kp kq : ℕ)
    (hD : D≠0)
    (hp : p.Prime) (hq : q.Prime) (hpq : p≠q)
    (hep : D.factorization p=ep) (heq : D.factorization q=eq)
    (hkp : 0<kp) (hkq : 0<kq) (hkpe : kp≤ep) (hkqe : kq≤eq)
    (hpM : M<(p^(ep-kp+1))*(p^(ep-kp+1)))
    (hqM : M<(q^(eq-kq+1))*(q^(eq-kq+1)))
    (hS : ∀ n∈S,0<n ∧ n≤M ∧ n∣D) :
    Disjoint (S.filter (fun n=>¬p^kp∣D/n)) (S.filter (fun n=>¬q^kq∣D/n)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro n hn hm
  obtain ⟨hnS,hnp⟩ := Finset.mem_filter.mp hn
  obtain ⟨_,hnq⟩ := Finset.mem_filter.mp hm
  obtain ⟨hnpos,hnM,hnd⟩ := hS n hnS
  have hdp := (cleared_weight_support D n p ep kp hp hD hnpos.ne' hnd hep hkp hkpe).mp hnp
  have hdq := (cleared_weight_support D n q eq kq hq hD hnpos.ne' hnd heq hkq hkqe).mp hnq
  exact high_prime_power_disjoint M n p q (ep-kp+1) (eq-kq+1) hnpos hnM hp hq hpq hpM hqM hdp hdq
#print axioms high_row_disjoint

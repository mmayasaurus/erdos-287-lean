import CompactPengRootQuarter
import Mathlib.NumberTheory.Primorial

namespace Erdos287.CompactPole
open scoped BigOperators

/-- The actual pre-sieve mirrors Xuyang Peng's public PreSieve.lean
(pinned 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef, Apache-2.0).
The numerical transfer to the reduced scale below is separate. -/
def compactPreSievePrimes (U D : ℕ) : Finset ℕ := Nat.primesLE U ∪ D.primeFactors

def compactPreSieveModulus (U D : ℕ) : ℕ := ∏ p ∈ compactPreSievePrimes U D, p

theorem compact_preSieve_prime {U D p : ℕ} (hp : p ∈ compactPreSievePrimes U D) :
    p.Prime := by
  rcases Finset.mem_union.mp hp with hp | hp
  · exact Nat.prime_of_mem_primesLE hp
  · exact Nat.prime_of_mem_primeFactors hp

theorem compact_preSieve_pos (U D : ℕ) : 0 < compactPreSieveModulus U D := by
  exact Finset.prod_pos fun p hp => (compact_preSieve_prime hp).pos

theorem compact_preSieve_squarefree (U D : ℕ) : Squarefree (compactPreSieveModulus U D) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
    fun p hp => (compact_preSieve_prime hp).squarefree
  change IsRelPrime p q
  rw [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (compact_preSieve_prime hp)
    (compact_preSieve_prime hq)).mpr hpq

theorem compact_preSieve_dvd_small {U D p : ℕ} (hp : p.Prime) (hpU : p ≤ U) :
    p ∣ compactPreSieveModulus U D :=
  Finset.dvd_prod_of_mem _ (Finset.mem_union_left _ (Nat.mem_primesLE.mpr ⟨hpU, hp⟩))

theorem compact_preSieve_dvd_factor {U D p : ℕ} (hD : D ≠ 0) (hp : p.Prime)
    (hpD : p ∣ D) : p ∣ compactPreSieveModulus U D :=
  Finset.dvd_prod_of_mem _
    (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hpD, hD⟩))

theorem compact_preSieve_le (U D : ℕ) (hD : 0 < D) :
    compactPreSieveModulus U D ≤ D * 4 ^ U := by
  have hprod := Finset.prod_union_inter (s₁ := Nat.primesLE U)
    (s₂ := D.primeFactors) (f := fun p : ℕ => p)
  have hpos : 1 ≤ ∏ p ∈ Nat.primesLE U ∩ D.primeFactors, p := by
    apply Nat.succ_le_of_lt
    apply Finset.prod_pos
    intro p hp
    exact (Nat.prime_of_mem_primesLE (Finset.mem_inter.mp hp).1).pos
  calc
    compactPreSieveModulus U D ≤ compactPreSieveModulus U D *
        (∏ p ∈ Nat.primesLE U ∩ D.primeFactors, p) := Nat.le_mul_of_pos_right _ hpos
    _ = (∏ p ∈ Nat.primesLE U, p) * (∏ p ∈ D.primeFactors, p) := hprod
    _ ≤ 4 ^ U * D := Nat.mul_le_mul
      (by simpa [← primorial_eq_prod_primesLE] using primorial_le_four_pow U)
      (Nat.le_of_dvd hD (Nat.prod_primeFactors_dvd D))
    _ = D * 4 ^ U := Nat.mul_comm _ _

/-- No separate modulus-size assumption is necessary for the reduced-scale
root estimate when the actual pre-sieve is used. This is only one analytic
budget; it does not establish the revised upper-range theorem. -/
theorem compact_peng_actual_presieve_root_quarter (k B D : ℕ)
    (hB : B = 4*10^18) (x : ℝ) (hk : 10^6 ≤ k)
    (hD : 0 < D) (hDb : D ≤ 2^(k^10))
    (hx : ((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ) ≤ x) :
    1000*(D:ℝ)*x*Real.log x*(100*Real.log x)^B*
      Real.exp (-((Real.log x)^(1/100:ℝ))/4) <
    x/(4*10^8*(compactPreSieveModulus (2^(2*k^6)) D:ℝ)*(k:ℝ)^(4*k)*(Real.log x)^k) := by
  apply compact_peng_root_quarter k B hB (D:ℝ) (compactPreSieveModulus (2^(2*k^6)) D:ℝ) x hk
  · exact_mod_cast (show 1≤D by omega)
  · exact_mod_cast (show 1≤compactPreSieveModulus (2^(2*k^6)) D from compact_preSieve_pos _ _)
  · exact_mod_cast hDb
  · exact_mod_cast compact_preSieve_le (2^(2*k^6)) D hD
  · exact hx

#print axioms compact_preSieve_squarefree
#print axioms compact_preSieve_le
#print axioms compact_peng_actual_presieve_root_quarter
end Erdos287.CompactPole

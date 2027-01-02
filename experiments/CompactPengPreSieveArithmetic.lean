import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic
namespace Erdos287

def preSievePrimes (U D : ℕ) : Finset ℕ := Nat.primesLE U ∪ D.primeFactors

def preSieveModulus (U D : ℕ) : ℕ := ∏ p ∈ preSievePrimes U D, p

theorem prime_of_mem_preSievePrimes {U D p : ℕ} (hp : p ∈ preSievePrimes U D) :
    p.Prime := by
  rcases Finset.mem_union.mp hp with hp | hp
  · exact Nat.prime_of_mem_primesLE hp
  · exact Nat.prime_of_mem_primeFactors hp

theorem preSieveModulus_pos (U D : ℕ) : 0 < preSieveModulus U D := by
  exact Finset.prod_pos fun p hp => (prime_of_mem_preSievePrimes hp).pos

theorem preSieveModulus_squarefree (U D : ℕ) : Squarefree (preSieveModulus U D) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
    fun p hp => (prime_of_mem_preSievePrimes hp).squarefree
  change IsRelPrime p q
  rw [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (prime_of_mem_preSievePrimes hp)
    (prime_of_mem_preSievePrimes hq)).mpr hpq

theorem dvd_preSieveModulus_of_small_prime {U D p : ℕ} (hp : p.Prime) (hpU : p ≤ U) :
    p ∣ preSieveModulus U D :=
  Finset.dvd_prod_of_mem _ (Finset.mem_union_left _ (Nat.mem_primesLE.mpr ⟨hpU, hp⟩))

theorem dvd_preSieveModulus_of_dvd {U D p : ℕ} (hD : D ≠ 0) (hp : p.Prime)
    (hpD : p ∣ D) : p ∣ preSieveModulus U D :=
  Finset.dvd_prod_of_mem _
    (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hpD, hD⟩))


end Erdos287

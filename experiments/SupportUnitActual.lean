import SupportUnitInjection
import Mathlib.Data.Rat.Defs
open scoped BigOperators
namespace Erdos287

/-- Rational support predicate: numerator absolute value and reduced
    denominator have no prime factors outside S. -/
def supportedRat (S : Finset ℕ) (q : ℚ) : Prop :=
    (∀ p∈q.num.natAbs.primeFactors,p∈S) ∧
    (∀ p∈q.den.primeFactors,p∈S)

def supportedNat (S : Finset ℕ) (n : ℕ) : Prop :=
    ∀ p∈n.primeFactors,p∈S

/-- A quotient of supported naturals can only use primes from
    their union. No cancellation can introduce a new prime. -/
theorem primeFactors_divisor (a b : ℕ) (hb:b≠0) (h:a∣b) :
    a.primeFactors⊆b.primeFactors := by
  intro p hp
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
    (Nat.dvd_of_mem_primeFactors hp).trans h,hb⟩

/-- A neighboring pair of supported integers generates an actual
    equation in rationals with prime support S∪{2}. The analytic
    S-unit counting bound is deliberately not assumed as an axiom. -/
theorem unit_pair_nat_support (S : Finset ℕ) (a b : ℕ)
    (ha:0<a) (hab:a<b) (hgap:b≤a+2)
    (hA:supportedNat S a) (hB:supportedNat S b) :
    let d := b-a
    (∀ p∈a.primeFactors,p∈insert 2 S) ∧
    (∀ p∈b.primeFactors,p∈insert 2 S) ∧
    (∀ p∈d.primeFactors,p∈insert 2 S) ∧
    (unitPairCode (a,b)).2.1+(unitPairCode (a,b)).2.2=1 := by
  dsimp only
  refine ⟨fun p hp=>Finset.mem_insert_of_mem (hA p hp),
    fun p hp=>Finset.mem_insert_of_mem (hB p hp),?_,unit_pair_code_sum a b hab⟩
  intro p hp
  have d : b-a=1 ∨ b-a=2 := by omega
  rcases d with hd|hd
  · rw [hd] at hp
    simp at hp
  · rw [hd] at hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have he := (Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp hpd
    simp [he]

#print axioms primeFactors_divisor
#print axioms unit_pair_nat_support
end Erdos287

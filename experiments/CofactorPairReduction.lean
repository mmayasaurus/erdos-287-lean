module
public import PairCorrelationReduction
public import Mathlib.Data.Nat.Prime.Basic
@[expose] public section
namespace Erdos287

/-- Adjacent excluded sites are governed by a primitive linear equation
    in the large primes, and their cofactors must be coprime. -/
theorem adjacent_cofactor_coprime (a b p q : Nat)
    (h : a*p+1=b*q) : a.Coprime b := by
  change a.gcd b=1
  have h1 : a.gcd b ∣ a*p := Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left _ _) _
  have h2 : a.gcd b ∣ b*q := Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right _ _) _
  have h3 : a.gcd b ∣ 1 := by
    rw [←h] at h2
    exact (Nat.dvd_add_iff_right h1).mpr h2
  exact Nat.dvd_one.mp h3

theorem eligible_cofactor_pair (M a b p q : Nat) (xs : List Nat)
    (hmax : ∀ d∈xs,d≤M) (hm : M∈xs) (hc : Counterexample xs)
    (hp : eligiblePrime M p) (hq : eligiblePrime M q)
    (h : a*p+1=b*q) (hhi : b*q≤M)
    (hB : 0<a*p/500) (hlo : M≤1358*(a*p/500)) : False := by
  apply eligible_pair_window M (a*p) p q xs hmax hm hc hp hq
  · exact Nat.dvd_mul_left _ _
  · rw [h];exact Nat.dvd_mul_left _ _
  · rwa [h]
  · exact hB
  · exact hlo

/-- If all eligible prime hits of a collection avoid adjacent sites,
    then a concrete count of crossing distances one is zero. -/
theorem no_eligible_cross_relation (M : Nat) (xs : List Nat)
    (hmax : ∀ d∈xs,d≤M) (hm : M∈xs) (hc : Counterexample xs) :
    ∀ a b p q : Nat, eligiblePrime M p → eligiblePrime M q →
      b*q≤M → 0<a*p/500 → M≤1358*(a*p/500) →
      a*p+1≠b*q := by
  intro a b p q hp hq hhi hB hlo he
  exact eligible_cofactor_pair M a b p q xs hmax hm hc hp hq he hhi hB hlo

/-- A large prime factor is unique above the square-root threshold,
    so each adjacent hit is assigned to a unique pair of cofactors. -/
theorem unique_large_prime_factor (M d p q : Nat)
    (hp : p.Prime) (hq : q.Prime)
    (hd : 0<d ∧ d≤M) (hprod : M<p*q)
    (hpd : p∣d) (hqd : q∣d) : p=q := by
  by_contra h
  exact large_primes_disjoint_in_range p q M d hp hq h hprod hd ⟨hpd,hqd⟩

theorem unique_large_cofactor (M d a b p q : Nat)
    (hp : p.Prime) (hq : q.Prime)
    (hd : 0<d ∧ d≤M) (hprod : M<p*q)
    (hpa : d=a*p) (hqb : d=b*q) : p=q ∧ a=b := by
  have hpd : p∣d := by rw [hpa];exact Nat.dvd_mul_left _ _
  have hqd : q∣d := by rw [hqb];exact Nat.dvd_mul_left _ _
  have h := unique_large_prime_factor M d p q hp hq hd hprod hpd hqd
  refine ⟨h,?_⟩
  subst q
  exact Nat.eq_of_mul_eq_mul_right hp.pos (hpa.symm.trans hqb)

#print axioms unique_large_cofactor
#print axioms adjacent_cofactor_coprime
#print axioms eligible_cofactor_pair
#print axioms no_eligible_cross_relation
end Erdos287

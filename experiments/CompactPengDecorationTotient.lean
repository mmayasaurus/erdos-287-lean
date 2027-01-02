import CompactPengDecorations
import Mathlib.NumberTheory.ArithmeticFunction.Totient
import Mathlib.Tactic
namespace Erdos287.CompactPole
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000
theorem product_primes_coprime {W : ℕ} (S : Finset (OutsidePrime W)) :
    (∏ p ∈ S, (p : ℕ)).Coprime W :=
  Nat.Coprime.prod_left fun p _ ↦ (p.property.1.coprime_iff_not_dvd).mpr p.property.2

theorem squarefree_eq_of_prime_divisors {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (h : ∀ p : ℕ, p.Prime → (p ∣ a ↔ p ∣ b)) : a = b := by
  calc
    a = ∏ p ∈ a.primeFactors, p := (Nat.prod_primeFactors_of_squarefree ha).symm
    _ = ∏ p ∈ b.primeFactors, p := by
      congr 1
      ext p
      rw [Nat.mem_primeFactors_of_ne_zero ha.ne_zero, Nat.mem_primeFactors_of_ne_zero hb.ne_zero]
      exact and_congr_right (h p)
    _ = b := Nat.prod_primeFactors_of_squarefree hb

theorem assemble_pairwise_coprime {k W : ℕ} (a : PrimeDecoration k W) :
    Pairwise (fun i j : Fin k ↦ (Nat.lcm ((assemble a).1 i) ((assemble a).2 i)).Coprime (Nat.lcm ((assemble a).1 j) ((assemble a).2 j))) := by
  let q : Fin k → ℕ := fun i ↦ Nat.lcm ((assemble a).1 i) ((assemble a).2 i)
  have hW (i : Fin k) : W.Coprime (q i) := by
    apply Nat.Coprime.of_dvd_right (Nat.lcm_dvd_mul _ _)
    exact (product_primes_coprime (leftPrimes a i)).symm.mul_right
      (product_primes_coprime (rightPrimes a i)).symm
  have hq : Pairwise (fun i j ↦ (q i).Coprime (q j)) := by
    intro i j hij
    apply Nat.coprime_of_dvd'
    intro p hp hpi hpj
    have hpW : ¬p ∣ W := fun h ↦ hp.not_dvd_one ((hW i).gcd_eq_one ▸ Nat.dvd_gcd h hpi)
    let r : OutsidePrime W := ⟨p, hp, hpW⟩
    have hi : p ∣ (assemble a).1 i ∨ p ∣ (assemble a).2 i :=
      hp.dvd_mul.mp (hpi.trans (Nat.lcm_dvd_mul _ _))
    have hj : p ∣ (assemble a).1 j ∨ p ∣ (assemble a).2 j :=
      hp.dvd_mul.mp (hpj.trans (Nat.lcm_dvd_mul _ _))
    change (r : ℕ) ∣ (assemble a).1 i ∨ (r : ℕ) ∣ (assemble a).2 i at hi
    change (r : ℕ) ∣ (assemble a).1 j ∨ (r : ℕ) ∣ (assemble a).2 j at hj
    rw [prime_dvd_assemble_left, prime_dvd_assemble_right] at hi hj
    cases hs : a r <;> simp_all
  exact hq

theorem prime_dvd_lcm_iff {p d e : ℕ} (hp : p.Prime) : p ∣ Nat.lcm d e ↔ p ∣ d ∨ p ∣ e :=
  ⟨fun h ↦ hp.dvd_mul.mp (h.trans (Nat.lcm_dvd_mul _ _)),
    fun h ↦ h.elim (fun h ↦ h.trans (Nat.dvd_lcm_left _ _)) (fun h ↦ h.trans (Nat.dvd_lcm_right _ _))⟩

theorem assemble_modulus_product {k W : ℕ} (a : PrimeDecoration k W) :
    (∏ i, Nat.lcm ((assemble a).1 i) ((assemble a).2 i)) = ∏ p ∈ a.support, (p : ℕ) := by
  let P := ∏ p ∈ a.support, (p : ℕ)
  let q : Fin k → ℕ := fun i ↦ Nat.lcm ((assemble a).1 i) ((assemble a).2 i)
  have hqdiv (i : Fin k) : q i ∣ P := by
    apply Nat.lcm_dvd
    · exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    · exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have hPsq : Squarefree P := product_primes_squarefree a.support
  have hqsq : Squarefree (∏ i, q i) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro i _ j _ hij
      exact Nat.coprime_iff_isRelPrime.mp (assemble_pairwise_coprime a hij)
    · intro i _
      exact hPsq.squarefree_of_dvd (hqdiv i)
  apply squarefree_eq_of_prime_divisors hqsq hPsq
  intro p hp
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    exact hi.trans (hqdiv i)
  · intro h
    obtain ⟨r, hr, hpr⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    have hpEq : p = (r : ℕ) := ((r.property.1.dvd_iff_eq hp.ne_one).mp hpr).symm
    have hnr : a r ≠ PrimeState.absent := Finsupp.mem_support_iff.mp hr
    rw [hpEq]
    cases hs : a r with
    | absent => exact (hnr hs).elim
    | left i =>
      exact ((prime_dvd_assemble_left a r i).mpr (Or.inl hs)).trans
        ((Nat.dvd_lcm_left _ _).trans (Finset.dvd_prod_of_mem q (Finset.mem_univ i)))
    | right i =>
      exact ((prime_dvd_assemble_right a r i).mpr (Or.inl hs)).trans
        ((Nat.dvd_lcm_right _ _).trans (Finset.dvd_prod_of_mem q (Finset.mem_univ i)))
    | both i =>
      exact ((prime_dvd_assemble_left a r i).mpr (Or.inr hs)).trans
        ((Nat.dvd_lcm_left _ _).trans (Finset.dvd_prod_of_mem q (Finset.mem_univ i)))

theorem assemble_totient_product {k W : ℕ} (a : PrimeDecoration k W) :
    (∏ j, (Nat.lcm ((assemble a).1 j) ((assemble a).2 j)).totient) =
      ∏ p ∈ a.support, ((p : ℕ) - 1) := by
  have hq : Set.Pairwise ((Finset.univ : Finset (Fin k)) : Set (Fin k))
      (fun j l ↦ (Nat.lcm ((assemble a).1 j) ((assemble a).2 j)).Coprime
        (Nat.lcm ((assemble a).1 l) ((assemble a).2 l))) := by
    intro j _ l _ hjl
    exact assemble_pairwise_coprime a hjl
  have hp : Set.Pairwise (a.support : Set (OutsidePrime W)) (fun p q ↦ (p : ℕ).Coprime q) := by
    intro p _ q _ hpq
    exact (Nat.coprime_primes p.property.1 q.property.1).mpr (fun h ↦ hpq (Subtype.ext h))
  have hφq : Nat.totient (∏ j, Nat.lcm ((assemble a).1 j) ((assemble a).2 j)) =
      ∏ j, (Nat.lcm ((assemble a).1 j) ((assemble a).2 j)).totient :=
    ArithmeticFunction.IsMultiplicative.map_prod _ ArithmeticFunction.isMultiplicative_totient _ hq
  have hφp : Nat.totient (∏ p ∈ a.support, (p : ℕ)) = ∏ p ∈ a.support, (p : ℕ).totient :=
    ArithmeticFunction.IsMultiplicative.map_prod _ ArithmeticFunction.isMultiplicative_totient _ hp
  rw [← hφq, assemble_modulus_product, hφp]
  exact Finset.prod_congr rfl (fun p _ ↦ Nat.totient_prime p.property.1)


#print axioms assemble_totient_product
end
end Erdos287.CompactPole

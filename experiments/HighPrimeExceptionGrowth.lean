import RowNumeratorException
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.ModEq
open scoped BigOperators
namespace Erdos287

/-- The number of prime exceptions contributed by a fixed positive
    numerator is controlled by its size, not by the number of subsets
    producing it. -/
theorem numerator_large_prime_budget (P : Finset ℕ) (N L B : ℕ)
    (hN : 0<N) (hP : ∀ p∈P, p.Prime ∧ L≤p)
    (hbound : N < L^(B+1)) :
    (P.filter (fun p=>p∣N)).card ≤ B := by
  classical
  let Q := P.filter (fun p=>p∣N)
  have hc : (Q:Set ℕ).Pairwise (fun p q=>IsCoprime (p:ℤ) (q:ℤ)) := by
    intro p hp q hq hn
    have hp' := (hP p (Finset.mem_filter.mp hp).1).1
    have hq' := (hP q (Finset.mem_filter.mp hq).1).1
    exact ((Nat.coprime_primes hp' hq').2 hn).isCoprime
  have hdi : (∏ p∈Q,(p:ℤ))∣(N:ℤ) :=
    Finset.prod_dvd_of_coprime hc (fun p hp=>by exact_mod_cast (Finset.mem_filter.mp hp).2)
  have hd : (∏ p∈Q,p)∣N := by
    rw [←Nat.cast_prod] at hdi
    exact_mod_cast hdi
  have hprod : L^Q.card ≤ ∏ p∈Q,p := by
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod (fun p hp=>(hP p (Finset.mem_filter.mp hp).1).2)
  have hle := hprod.trans (Nat.le_of_dvd hN hd)
  change Q.card ≤ B
  by_contra! hn
  have hl : 0<L := by
    by_contra! h
    have he : L=0 := by omega
    simp [he] at hbound
  have hh := Nat.pow_le_pow_right hl (show B+1≤Q.card from by omega)
  omega

theorem distinct_numerator_exception_budget (P A : Finset ℕ) (L B : ℕ)
    (hP : ∀ p∈P, p.Prime ∧ L≤p)
    (hA : ∀ n∈A, 0<n → n<L^(B+1)) :
    (possibleBadPrimes P A).card ≤ (A.filter (fun n=>0<n)).card*B := by
  apply bad_prime_union_bound
  intro n hn hp
  exact numerator_large_prime_budget P n L B hp hP (hA n hn hp)

#print axioms numerator_large_prime_budget
#print axioms distinct_numerator_exception_budget
end Erdos287

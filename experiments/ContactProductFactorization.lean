import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import HighPrimeDisjoint
open scoped BigOperators
namespace Erdos287

/-- The large prime part above sqrt(M) is either empty or a single
    prime, and its valuation is exactly one. -/
theorem large_factor_unique (M Y n p q : ℕ)
    (hY : M<Y*Y) (hn : 0<n) (hnM : n≤M)
    (hp : p.Prime) (hq : q.Prime)
    (hpY : Y≤p) (hqY : Y≤q) (hdp : p∣n) (hdq : q∣n) :
    p=q := by
  by_contra hne
  have hpp : Y*Y≤p*p := Nat.mul_le_mul hpY hpY
  have hqq : Y*Y≤q*q := Nat.mul_le_mul hqY hqY
  exact high_prime_power_disjoint M n p q 1 1 hn hnM hp hq hne
    (by simpa using hY.trans_le hpp) (by simpa using hY.trans_le hqq)
    (by simpa using hdp) (by simpa using hdq)

/-- The total log prime factorization is the exact logarithm of n. -/
theorem prime_factor_log_sum (n : ℕ) (hn : n≠0) :
    (∑ p∈n.primeFactors,(n.factorization p:ℝ)*Real.log p)=Real.log n := by
  classical
  have hprod : (∏ p∈n.primeFactors,p^(n.factorization p))=n := by
    rw [←Nat.prod_factorization_eq_prod_primeFactors]
    exact Nat.prod_factorization_pow_eq_self hn
  have hp0 : ∀ p∈n.primeFactors, (p:ℝ)≠0 := by
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hcast : (∏ p∈n.primeFactors,(p:ℝ)^(n.factorization p))=(n:ℝ) := by
    exact_mod_cast hprod
  rw [←hcast,Real.log_prod (fun p hp=>pow_ne_zero _ (hp0 p hp))]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Real.log_pow]

/-- Exact decomposition into small- and large-prime log weights. -/
theorem log_factor_split (n Y : ℕ) (hn : n≠0) :
    (∑ p∈n.primeFactors.filter (fun p=>Y≤p),(n.factorization p:ℝ)*Real.log p)
    = Real.log n -
      (∑ p∈n.primeFactors.filter (fun p=>¬Y≤p),(n.factorization p:ℝ)*Real.log p) := by
  classical
  have h := Finset.sum_filter_add_sum_filter_not n.primeFactors
    (fun p=>Y≤p) (fun p=>(n.factorization p:ℝ)*Real.log p)
  rw [prime_factor_log_sum n hn] at h
  linarith

#print axioms large_factor_unique
#print axioms prime_factor_log_sum
#print axioms log_factor_split
end Erdos287

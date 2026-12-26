import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

private theorem succ_le_two_pow (a:ℕ) : a+1≤2^a := by
  induction a with
  | zero => norm_num
  | succ a ih =>
    rw [pow_succ]
    omega

/-- Uniform elementary bound on one factor in the divisor product. -/
theorem divisor_local_budget (k p a:ℕ) (hk:0<k) (hp:2≤p) :
    (a+1)^k≤(if 2^k≤p then 1 else (k+1)^k)*p^a := by
  split_ifs with h
  · rw [one_mul]
    calc
      _≤(2^a)^k := Nat.pow_le_pow_left (succ_le_two_pow a) _
      _=(2^k)^a := by rw [←pow_mul,←pow_mul,mul_comm a k]
      _≤p^a := Nat.pow_le_pow_left h _
  · let b := a/k
    let r := a%k
    have hr : r<k := Nat.mod_lt _ hk
    have ha : a=k*b+r := by simpa [b,r] using (Nat.div_add_mod a k).symm
    have h1 : a+1≤(k+1)*(b+1) := by nlinarith
    have h2 : a+1≤(k+1)*2^b :=
      h1.trans (Nat.mul_le_mul_left _ (succ_le_two_pow b))
    calc
      _≤((k+1)*2^b)^k := Nat.pow_le_pow_left h2 _
      _=(k+1)^k*2^(b*k) := by rw [mul_pow,←pow_mul]
      _≤(k+1)^k*2^a := by
        apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_right (by decide : 0<2)
        nlinarith
      _≤(k+1)^k*p^a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)

/-- A completely effective, integer-only divisor growth estimate.
    For every k>0, tau(n)^k is bounded by a constant times n. -/
theorem divisor_power_budget (n k:ℕ) (hn:0<n) (hk:0<k) :
    n.divisors.card^k≤(k+1)^(k*2^k)*n := by
  classical
  rw [Nat.card_divisors hn.ne',← Finset.prod_pow]
  let f := fun p:ℕ=>if 2^k≤p then 1 else (k+1)^k
  have hprod : ∏ p∈n.primeFactors,f p≤(k+1)^(k*2^k) := by
    let small := n.primeFactors.filter (fun p=>p<2^k)
    have hs : small⊆Finset.range (2^k) := by
      intro p hp
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    have hcard : small.card≤2^k := by
      simpa using Finset.card_le_card hs
    have he : ∏ p∈n.primeFactors,f p = ∏ p∈small,(k+1)^k := by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro p hp
      dsimp [f]
      by_cases h:p<2^k
      · simp [h, Nat.not_le.mpr h]
      · simp [h, Nat.le_of_not_gt h]
    rw [he,Finset.prod_const,←pow_mul]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hcard)
  calc
    _≤∏ p∈n.primeFactors,f p*p^(n.factorization p) :=
      Finset.prod_le_prod' (fun p hp=>divisor_local_budget k p _ hk
        (Nat.prime_of_mem_primeFactors hp).two_le)
    _=(∏ p∈n.primeFactors,f p)*(∏ p∈n.primeFactors,p^(n.factorization p)) := by rw [Finset.prod_mul_distrib]
    _≤(k+1)^(k*2^k)*n := by
      have he : ∏ p∈n.primeFactors,p^(n.factorization p)=n := by
        exact (Nat.prod_factorization_eq_prod_primeFactors (n:=n) (fun p a=>p^a)).symm.trans
          (Nat.prod_factorization_pow_eq_self hn.ne')
      rw [he]
      exact Nat.mul_le_mul_right _ hprod
#print axioms divisor_local_budget
#print axioms divisor_power_budget
end Erdos287

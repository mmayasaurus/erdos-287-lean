import Mathlib.Tactic
open scoped BigOperators
namespace CrossNeutralBudget

theorem flip_numerator (n m : ℚ) (hn : 0<n) (hm : 0<m) :
    1/(n*(n+1))-1/(m*(m+1)) =
      ((m-n)*(m+n+1))/(n*(n+1)*m*(m+1)) := by
  have hn0 : n ≠ 0 := ne_of_gt hn
  have hm0 : m ≠ 0 := ne_of_gt hm
  have hn1 : n+1 ≠ 0 := by positivity
  have hm1 : m+1 ≠ 0 := by positivity
  field_simp
  ring

theorem cross_neutral_bound (n m M : ℕ) (S : Finset ℕ) (Q : ℕ→ℕ)
    (hn : n<m) (hm : m<M) (hQ : ∀ i∈S, 0<Q i)
    (h : (∏ i∈S,Q i) ∣ (m-n)*(m+n+1)) :
    (∏ i∈S,Q i) < 2*M^2 := by
  have hpos : 0 < (m-n)*(m+n+1) := Nat.mul_pos (Nat.sub_pos_of_lt hn) (by omega)
  have hle := Nat.le_of_dvd hpos h
  have h1 : m-n < M := by omega
  have h2 : m+n+1 ≤ 2*M := by omega
  have hh : (m-n)*(m+n+1) < M*(2*M) :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (by omega)) (Nat.mul_le_mul_left M h2)
  nlinarith

theorem cross_neutral_count (n m M B : ℕ) (S : Finset ℕ) (Q : ℕ→ℕ)
    (hn : n<m) (hm : m<M) (hB : 0<B)
    (hQ : ∀ i∈S, B≤Q i)
    (h : (∏ i∈S,Q i) ∣ (m-n)*(m+n+1)) :
    B^S.card < 2*M^2 := by
  have hb := cross_neutral_bound n m M S Q hn hm (fun i hi=>lt_of_lt_of_le hB (hQ i hi)) h
  have hh : B^S.card ≤ ∏ i∈S,Q i := by
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod' hQ
  exact lt_of_le_of_lt hh hb

theorem coprime_cross_neutral_count (n m M B : ℕ) (S : Finset ℕ) (Q : ℕ→ℕ)
    (hn : n<m) (hm : m<M) (hB : 0<B)
    (hQ : ∀ i∈S, B≤Q i)
    (hc : ∀ i∈S, ∀ j∈S, i≠j → Nat.Coprime (Q i) (Q j))
    (hd : ∀ i∈S, Q i ∣ (m-n)*(m+n+1)) :
    B^S.card < 2*M^2 := by
  apply cross_neutral_count n m M B S Q hn hm hB hQ
  have hh : (∏ i∈S,(Q i:ℤ)) ∣ (((m-n)*(m+n+1):ℕ):ℤ) :=
    Finset.prod_dvd_of_coprime (fun i hi j hj hij=>(hc i hi j hj hij).isCoprime)
      (fun i hi=>by exact_mod_cast hd i hi)
  exact_mod_cast hh

/-- If cross-group moduli all exceed the endpoint itself, at most two
such independent moduli can be neutral on a nonzero exchange (for M≥2). -/
theorem at_most_two_large_neutral (n m M : ℕ) (S : Finset ℕ) (Q : ℕ→ℕ)
    (hn : n<m) (hm : m<M) (hM : 2≤M)
    (hQ : ∀ i∈S, M≤Q i)
    (hc : ∀ i∈S, ∀ j∈S, i≠j → Nat.Coprime (Q i) (Q j))
    (hd : ∀ i∈S, Q i ∣ (m-n)*(m+n+1)) :
    S.card≤2 := by
  have hb := coprime_cross_neutral_count n m M M S Q hn hm (by omega) hQ hc hd
  by_contra! h
  have he : M^3 ≤ M^S.card := Nat.pow_le_pow_right (by omega) (by omega)
  have hm3 : 2*M^2≤M^3 := by nlinarith
  omega

#print axioms at_most_two_large_neutral
#print axioms coprime_cross_neutral_count
#print axioms flip_numerator
#print axioms cross_neutral_count
end CrossNeutralBudget

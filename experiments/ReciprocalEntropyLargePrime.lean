import ReciprocalEntropySplit
open scoped BigOperators
namespace Erdos287

/-- A set of integers divisible by a positive integer p has at most
    floor(K/p) members below K, via injective division. -/
theorem multiple_sites_bound (K p : ℕ) (hp : 0<p) :
    ((Finset.Icc 1 K).filter (fun n=>p∣n)).card≤K/p := by
  classical
  have h := Finset.card_le_card_of_injOn (fun n : ℕ=>n/p)
    (s:=(Finset.Icc 1 K).filter (fun n=>p∣n))
    (t:=Finset.Icc 1 (K/p)) (by
      intro n hn
      obtain ⟨hn,hdiv⟩ := Finset.mem_filter.mp hn
      obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hn
      have hq := Nat.div_mul_cancel hdiv
      have hnz : n/p ≠ 0 := by intro hz; simp [hz] at hq; omega
      exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hnz,Nat.div_le_div_right hhi⟩)
    (by
      intro a ha b hb hab
      have h1 := Nat.div_mul_cancel (Finset.mem_filter.mp ha).2
      have h2 := Nat.div_mul_cancel (Finset.mem_filter.mp hb).2
      change a/p=b/p at hab
      rw [hab,h2] at h1
      exact h1.symm)
  simpa using h

/-- Every site outside the smooth set is covered by a large-prime
    multiple row. No independence or uniqueness is needed for this
    cardinality upper bound. -/
theorem nonsmooth_card_bound (K : ℕ) (P V : Finset ℕ)
    (hP : ∀ p∈P,0<p)
    (hcover : ∀ n∈Finset.Icc 1 K\V, ∃ p∈P,p∣n) :
    (Finset.Icc 1 K\V).card≤∑ p∈P,K/p := by
  classical
  let U := Finset.Icc 1 K
  let f := fun p=>U.filter (fun n=>p∣n)
  have hsub : U\V⊆P.biUnion f := by
    intro n hn
    obtain ⟨p,hp,hdiv⟩ := hcover n hn
    exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hn).1,hdiv⟩⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun p hp=>multiple_sites_bound K p (hP p hp))))

/-- Exact finite upper bound underlying the subexponential entropy
    estimate. B bounds the integer numerator in the smooth portion;
    the exponent counts sites divisible by the chosen large primes. -/
theorem reciprocal_entropy_large_prime (K D B : ℕ) (P V : Finset ℕ)
    (hD : 0<D) (hp : ∀ p∈P,0<p)
    (hd : ∀ n∈Finset.Icc 1 K∩V,0<n ∧ n∣D)
    (hB : ∑ n∈Finset.Icc 1 K∩V,D/n≤B)
    (hcover : ∀ n∈Finset.Icc 1 K\V,∃ p∈P,p∣n) :
    (subsetValues (Finset.Icc 1 K) (fun n=>(1:ℚ)/n)).card ≤
      (B+1)*2^(∑ p∈P,K/p) := by
  exact (reciprocal_entropy_split (Finset.Icc 1 K) V D B hD hd hB).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (nonsmooth_card_bound K P V hp hcover)))

#print axioms multiple_sites_bound
#print axioms nonsmooth_card_bound
#print axioms reciprocal_entropy_large_prime
end Erdos287

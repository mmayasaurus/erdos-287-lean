module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
namespace Erdos287
open Finset
open scoped BigOperators

/-- Every possible obstruction to complete omission of a high prime
row is a prime divisor of a positive cleared numerator from a fixed
finite set. This isolates the counting condition from row geometry. -/
def possibleBadPrimes (P N : Finset ℕ) : Finset ℕ :=
  P.filter (fun p => ∃ n ∈ N, 0<n ∧ p ∣ n)

/-- If any numerator admits fewer than B prime factors in the tested
band, the union of bad-prime exceptions is at most B times the number
of positive distinct numerators. -/
theorem bad_prime_union_bound (P N : Finset ℕ) (B : ℕ)
    (h : ∀ n ∈ N, 0<n → (P.filter (fun p => p∣n)).card ≤ B) :
    (possibleBadPrimes P N).card ≤ (N.filter (fun n => 0<n)).card * B := by
  classical
  let N' := N.filter (fun n => 0<n)
  have he : possibleBadPrimes P N = N'.biUnion (fun n => P.filter (fun p => p∣n)) := by
    ext p
    simp only [possibleBadPrimes, mem_filter, mem_biUnion, N']
    constructor
    · rintro ⟨hp,n,hn,hpos,hd⟩
      exact ⟨n,⟨hn,hpos⟩, hp,hd⟩
    · rintro ⟨n,⟨hn,hpos⟩,hp,hd⟩
      exact ⟨hp,n,hn,hpos,hd⟩
  rw [he]
  calc
    _ ≤ ∑ n ∈ N', (P.filter (fun p => p∣n)).card := card_biUnion_le
    _ ≤ ∑ _n ∈ N', B := sum_le_sum (fun n hn => h n (mem_filter.mp hn).1 (mem_filter.mp hn).2)
    _ = N'.card*B := by simp

#print axioms bad_prime_union_bound
end Erdos287

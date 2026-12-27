module
public import MinCountAffine
public import AnchorSizeSharp
@[expose] public section
namespace Erdos287
open scoped BigOperators

/-- Every possible position of the single unit gap is realized by a
gap-valid path of minimum cardinality on an odd-width segment. -/
def oddMinPath (a k t : Nat) : List Nat :=
  (List.range (k+2)).map (fun i => if i≤t then a+2*i else a+2*i-1)

theorem odd_min_path_length (a k t : Nat) :
    (oddMinPath a k t).length=k+2 := by simp [oddMinPath]

theorem odd_min_path_gaps (a k t : Nat) :
    smallGaps (oddMinPath a k t) := by
  apply gaps_of_adjacent_indices
  intro i hi
  simp [oddMinPath] at hi ⊢
  split <;> split <;> omega

/-- The end-point condition holds when the switch is before the last gap. -/
theorem odd_min_path_end (a k t : Nat) (ht : t ≤ k) :
    (oddMinPath a k t)[k+1]'(by simp [oddMinPath])=a+2*k+1 := by
  simp [oddMinPath, show ¬ k+1≤t by omega]
  omega

theorem odd_min_path_switch (a k t : Nat) (ht : t<k)
    (w : Nat → ℤ) :
    (∑ i ∈ Finset.range (k+2), w (if i≤t+1 then a+2*i else a+2*i-1)) -
    (∑ i ∈ Finset.range (k+2), w (if i≤t then a+2*i else a+2*i-1)) =
    w (a+2*(t+1))-w (a+2*(t+1)-1) := by
  rw [←Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single (t+1)]
  · simp [show ¬ t+1≤t by omega]
  · intro i _ hi
    by_cases h : i≤t <;> simp [h, show (i≤t+1) = (i≤t) by
      apply propext
      omega]
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (by omega)))

#print axioms odd_min_path_gaps
#print axioms odd_min_path_end
#print axioms odd_min_path_switch
end Erdos287

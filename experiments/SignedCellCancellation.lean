module
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.ModEq
@[expose] public section
namespace Erdos287
open Finset
open scoped BigOperators
/-- A signed weighted sum cannot be divisible by p if exactly one
weight is nondivisible and its sign is ±1. This is an exact-change
obstruction, independent of the reciprocal sum's real magnitude. -/
theorem signed_unique_nondivisible (P : Finset ℕ) (w : ℕ → ℤ)
    (s : ℕ → ℤ) (p : ℤ) (i : ℕ) (hi : i∈P)
    (hnot : ¬ p∣w i)
    (hothers : ∀ j ∈ P, j≠i → p∣w j)
    (hs : s i=1 ∨ s i= -1) :
    ¬ p∣∑ j ∈ P, s j*w j := by
  intro h
  have hrest : p∣∑ j ∈ P.erase i, s j*w j := dvd_sum (fun j hj =>
    dvd_mul_of_dvd_right (hothers j (mem_erase.mp hj).2 (mem_erase.mp hj).1) _)
  rw [← sum_erase_add _ _ hi] at h
  have hterm : p∣s i*w i := by
    have hx := dvd_sub h hrest
    simpa using hx
  rcases hs with hpos|hneg
  · exact hnot (by simpa [hpos] using hterm)
  · exact hnot (by simpa [hneg] using hterm)

/-- If the changed sum equals a target numerator which is divisible
by p after clearing common denominators, the isolated signed row
makes that equality impossible. -/
theorem signed_target_ne (P : Finset ℕ) (w : ℕ → ℤ)
    (s : ℕ → ℤ) (p : ℤ) (i : ℕ) (hi : i∈P)
    (hnot : ¬ p∣w i)
    (hothers : ∀ j ∈ P, j≠i → p∣w j)
    (hs : s i=1 ∨ s i= -1) (t : ℤ) (ht : p∣t) :
    (∑ j ∈ P, s j*w j) ≠ t := by
  intro he
  apply signed_unique_nondivisible P w s p i hi hnot hothers hs
  rwa [he]

#print axioms signed_target_ne
#print axioms signed_unique_nondivisible
end Erdos287

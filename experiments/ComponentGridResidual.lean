import ComponentMassGrid
import Mathlib.Tactic
open scoped BigOperators
open Erdos287
/-! A fixed smooth background must lie on the same grid if all other
components do. The exact target is impossible whenever that background
has a denominator incompatible with the common grid. -/
theorem background_grid_required {ι : Type*} [DecidableEq ι]
    (T : Finset ι) (x : ι→ℚ) (S : ℤ) (b : ℚ)
    (hs : ∀ i∈T, IsIntegralQ ((S:ℚ)*x i))
    (ht : b+∑ i∈T,x i=1) :
    IsIntegralQ ((S:ℚ)*b) := by
  have hsum : IsIntegralQ ((S:ℚ)*(∑ i∈T,x i)) := by
    rw [Finset.mul_sum]
    exact integral_finset_sum _ _ hs
  have htotal : IsIntegralQ ((S:ℚ)*(b+∑ i∈T,x i)) := by
    rw [ht,mul_one]
    exact ⟨S,rfl⟩
  have hh := integral_sub _ _ htotal hsum
  convert hh using 1 <;> ring
theorem background_grid_obstruction {ι : Type*} [DecidableEq ι]
    (T : Finset ι) (x : ι→ℚ) (S : ℤ) (b : ℚ)
    (hs : ∀ i∈T, IsIntegralQ ((S:ℚ)*x i))
    (hbad : ¬ IsIntegralQ ((S:ℚ)*b)) :
    b+∑ i∈T,x i≠1 := fun ht => hbad (background_grid_required T x S b hs ht)
#print axioms background_grid_obstruction

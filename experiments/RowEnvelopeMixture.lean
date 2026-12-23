module
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
namespace Erdos287
open Finset
/-- Piecewise upper row envelope can be included in an integer
linear bound on mass whenever every size class satisfies the same
affine inequality. In particular the row need not be assigned one
size before using the inequality. -/
theorem row_affine_upper (S A : Finset ℕ) (w : ℕ→ℕ)
    (D c b : ℕ) (U : ℕ→ℕ)
    (henv : ∑ i∈S∩A,w i≤ U (S∩A).card)
    (hline : ∀ k≤A.card,D*U k≤c*k+b) :
    D*(∑ i∈S∩A,w i)≤c*(S∩A).card+b := by
  exact (Nat.mul_le_mul_left D henv).trans (hline _ (card_le_card inter_subset_right))
/-- A lower envelope with a linear affine minorant. -/
theorem row_affine_lower (S A : Finset ℕ) (w : ℕ→ℕ)
    (D c b : ℕ) (L : ℕ→ℕ)
    (henv : L (S∩A).card≤∑ i∈S∩A,w i)
    (hline : ∀ k≤A.card,c*k≤D*L k+b) :
    c*(S∩A).card≤D*(∑ i∈S∩A,w i)+b := by
  exact (hline _ (card_le_card inter_subset_right)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left D henv) b)
#print axioms row_affine_upper
#print axioms row_affine_lower
end Erdos287

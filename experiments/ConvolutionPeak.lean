module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
@[expose] public section
namespace Erdos287
open Finset
/-- A uniform upper bound on one half of a split subset count yields
a bound on every convolution coefficient. -/
theorem convolution_peak_bound {G : Type*} [DecidableEq G] [Fintype G] [AddGroup G]
    (A B : G→ℕ) (M : ℕ) (hA : ∀ g,A g≤M) (t : G) :
    (∑ g,A g*B (t-g))≤M*(∑ g,B (t-g)) := by
  rw [mul_sum]
  apply sum_le_sum
  intro g hg
  exact Nat.mul_le_mul_right _ (hA g)
/-- More robust: use a partial sum of products of count bounds. -/
theorem convolution_peak_pointwise {G : Type*} [Fintype G]
    (A B a b : G→ℕ) (hA : ∀ g,A g≤a g) (hB : ∀ g,B g≤b g) :
    (∑ g,A g*B g)≤∑ g,a g*b g := by
  apply sum_le_sum
  intro g hg
  exact Nat.mul_le_mul (hA g) (hB g)
#print axioms convolution_peak_bound
#print axioms convolution_peak_pointwise
end Erdos287
namespace Erdos287
open Finset
theorem convolution_energy_bound {G : Type*} [DecidableEq G] [Fintype G] [AddGroup G]
    (A B : G→ℕ) (t : G) :
    (∑ g,A g*B (t-g))^2≤(∑ g,A g^2)*(∑ g,B (t-g)^2) := by
  exact sum_mul_sq_le_sq_mul_sq univ A (fun g=>B (t-g))
#print axioms convolution_energy_bound
end Erdos287

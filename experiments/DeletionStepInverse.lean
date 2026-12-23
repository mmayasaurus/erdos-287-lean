module
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
namespace Erdos287
open Finset
/-- Alternating recurrence in an odd cyclic orbit determines the
starting count uniquely; no assumption of nonnegativity is needed. -/
theorem odd_cycle_inverse (n : ℕ) (g f : ℕ→ℤ)
    (hclose : g (2*n+1)=g 0)
    (hrec : ∀ i<2*n+1,f i=g i+g (i+1)) :
    2*g 0 = (∑ i∈range n,(f (2*i)-f (2*i+1)))+f (2*n) := by
  have ht : ∀ k≤n,(∑ i∈range k,(f (2*i)-f (2*i+1)))=g 0-g (2*k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,ih (by omega),hrec (2*k) (by omega),hrec (2*k+1) (by omega)]
      rw [show 2*(k+1)=2*k+1+1 by omega]
      omega
  rw [ht n (by omega),hrec (2*n) (by omega),hclose]
  omega
#print axioms odd_cycle_inverse
end Erdos287

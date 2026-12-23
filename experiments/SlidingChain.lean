module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel
@[expose] public section
namespace Erdos287
open Finset
/-- Sliding window along a cyclic arithmetic progression. The difference
between consecutive window sums is just the entering term minus the
leaving term. Holds over any additive commutative group. -/
theorem chain_window_step {G C : Type*} [AddCommGroup G] [AddCommGroup C]
    (f : G→C) (a t : G) (r : ℕ) :
    (∑ j∈range (r+1), f (t+a-j•a)) -
      (∑ j∈range (r+1), f (t-j•a)) =
      f (t+a)-f (t-r•a) := by
  rw [sum_range_succ',sum_range_succ]
  simp only [zero_nsmul,sub_zero,succ_nsmul]
  have he : (∑ j∈range r, f (t+a-(j•a+a))) =
      ∑ j∈range r,f (t-j•a) := by
    apply sum_congr rfl
    intro j hj
    congr 1
    abel
  rw [he]
  abel
#print axioms chain_window_step
end Erdos287

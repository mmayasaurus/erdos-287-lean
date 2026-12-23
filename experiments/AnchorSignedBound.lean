module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
@[expose] public section
namespace Erdos287
open Finset
/-- The anchored signed real-frequency sum is positive if its
negative contribution is smaller than the constant term.
Unlike an absolute-value bound this is sensitive to the target. -/
theorem anchored_negative_part_positive (I : Finset ℕ) (f : ℕ→ℝ)
    (h : 2*(∑ i∈I,max 0 (-f i))<1) :
    0<1+2*(∑ i∈I,f i) := by
  have hf : ∀ i∈I,-max 0 (-f i)≤f i := by
    intro i hi
    have h := le_max_right 0 (-f i)
    linarith
  have hs := sum_le_sum hf
  rw [sum_neg_distrib] at hs
  linarith
/-- This signed sufficient condition can pass strictly more often
than a bound on all magnitudes. -/
theorem example_negative_bound_strictly_better :
    2*(max (0:ℝ) (-(3/4:ℝ))+max 0 (-(-1/8:ℝ)))<1 ∧
    ¬2*(|(3/4:ℝ)|+|(-1/8:ℝ)|)<1 := by norm_num
#print axioms anchored_negative_part_positive
end Erdos287

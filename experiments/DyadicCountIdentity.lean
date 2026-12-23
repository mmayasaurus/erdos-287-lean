module
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
namespace Erdos287
open Finset
/-- A chain of doubling offsets and deletion recurrence gives an
exact telescoping relation for additional child count positions.
Generalizes Rosa's integer count identity to arbitrary offset chains. -/
theorem offset_chain_count_identity {G : Type*} [AddCommGroup G]
    (k : ℕ) (h : ℕ→G) (f : G→ℤ) (g : ℕ→G→ℤ) (x : G)
    (hstep : ∀ i<k,h (i+1)=h i+h i)
    (hrec : ∀ i<k,∀ y,f y=g i y+g i (y-h i))
    (hend : f (x-h k)=f (x-h 0)) :
    (k:ℤ)*f x = ∑ i∈range k,(g i x+g i (x-h i-h i-h i)) := by
  have H : ∀ i<k,
      g i x+g i (x-h i-h i-h i)=f x+f (x-h (i+1))-f (x-h i) := by
    intro i hi
    have h1:=hrec i hi x
    have h2:=hrec i hi (x-h i)
    have h3:=hrec i hi (x-h (i+1))
    rw [hstep i hi] at h3 ⊢
    have e1 : x-(h i+h i)=x-h i-h i := by abel
    rw [e1] at h3 ⊢
    omega
  calc
    _ = ∑ i∈range k,f x := by simp
    _ = ∑ i∈range k, (f x+f (x-h (i+1))-f (x-h i)) := by
      rw [sum_sub_distrib,sum_add_distrib]
      have he : (∑ i∈range k,f (x-h (i+1))) - ∑ i∈range k,f (x-h i)=0 := by
        have hh : ∑ i∈range k,(f (x-h (i+1))-f (x-h i))=f (x-h k)-f (x-h 0) := by
          clear hstep hrec hend H
          induction k with
          | zero=>simp
          | succ k ih=>rw [sum_range_succ,ih];omega
        rw [sum_sub_distrib,hend,sub_self] at hh
        exact hh
      omega
    _ = _ := by apply sum_congr rfl;intro i hi;exact (H i (mem_range.mp hi)).symm
#print axioms offset_chain_count_identity
end Erdos287

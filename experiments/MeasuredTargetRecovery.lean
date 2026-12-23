module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
namespace Erdos287
open Finset
/-- A certificate need only reconstruct one target linear functional,
not the entire kernel or count vector. The measured rows are arbitrary. -/
theorem measured_target_recovery {n : ℕ} {ι κ : Type*}
    (I : Finset ι) (J : Finset κ)
    (t : ι → ZMod n) (C : κ → ι → ZMod n)
    (a : κ → ZMod n) (g : ι → ZMod n)
    (hcert : ∀ i∈I, t i=∑ j∈J,a j*C j i)
    (hmeas : ∀ j∈J, (∑ i∈I,C j i*g i)=0) :
    (∑ i∈I,t i*g i)=0 := by
  calc
    (∑ i∈I,t i*g i) = ∑ i∈I,(∑ j∈J,a j*C j i)*g i := by
      apply sum_congr rfl
      intro i hi
      rw [hcert i hi]
    _ = ∑ i∈I,∑ j∈J,(a j*C j i)*g i := by
      simp_rw [sum_mul]
    _ = ∑ j∈J,∑ i∈I,(a j*C j i)*g i := sum_comm
    _ = ∑ j∈J,a j*(∑ i∈I,C j i*g i) := by
      apply sum_congr rfl
      intro j hj
      simp_rw [mul_sum,mul_assoc]
    _ = 0 := by
      apply sum_eq_zero
      intro j hj
      rw [hmeas j hj,mul_zero]
#print axioms measured_target_recovery
end Erdos287

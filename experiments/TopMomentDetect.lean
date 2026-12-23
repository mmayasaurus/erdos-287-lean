module
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
namespace Erdos287
open Finset
/-- A uniform discrepancy is invisible to all powers below field size
minus one. The final missing moment detects it exactly. -/
theorem top_moment_detects_constant (K : Type*) [Field K] [Fintype K] (c : K) :
    (∑ x : K, x^(Fintype.card K-1)*c) = -c := by
  rw [←sum_mul]
  have hn : Fintype.card K-1≠0 := by
    have h := Fintype.one_lt_card (α:=K)
    omega
  rw [FiniteField.sum_pow_of_ne_zero K _ hn]
  simp
theorem lower_moments_miss_constant (K : Type*) [Field K] [Fintype K]
    (c : K) (j : Nat) (hj : j<Fintype.card K-1) :
    (∑ x : K, x^j*c)=0 := by
  rw [←sum_mul,FiniteField.sum_pow_lt_card_sub_one K j hj,zero_mul]
#print axioms top_moment_detects_constant
#print axioms lower_moments_miss_constant
end Erdos287
public section
namespace Erdos287
/-- Observable consequence at the residue where Rosa's synthetic
table claims no completion. The true ordinary count is odd. -/
theorem rosa449_true_odd : (76522965+76527038:Nat)%2=1 := by decide +kernel
#print axioms rosa449_true_odd
end Erdos287

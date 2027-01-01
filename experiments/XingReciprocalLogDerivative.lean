import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic
namespace Erdos287
open scoped BigOperators
open Polynomial
noncomputable section
def xingShiftProduct (S:Finset ℤ):Polynomial ℚ :=
  ∏ x∈S,(X+C (x:ℚ))
theorem xing_shift_product_eval (S:Finset ℤ) (L:ℚ):
    (xingShiftProduct S).eval L=∏ x∈S,(L+(x:ℚ)):=by
  unfold xingShiftProduct
  rw [Polynomial.eval_prod]
  simp
theorem xing_shift_product_positive (S:Finset ℤ) (L:ℚ)
    (hL:0<L) (hS:∀ x∈S,0≤x):
    0<(xingShiftProduct S).eval L:=by
  rw [xing_shift_product_eval]
  apply Finset.prod_pos
  intro x hx
  have hh:(0:ℚ)≤x:=by exact_mod_cast hS x hx
  linarith
theorem xing_shift_product_log_derivative (S:Finset ℤ) (L:ℚ)
    (hL:0<L) (hS:∀ x∈S,0≤x):
    (xingShiftProduct S).derivative.eval L=
    (xingShiftProduct S).eval L*(∑ x∈S,(1:ℚ)/(L+x)):=by
  classical
  unfold xingShiftProduct
  rw [Polynomial.derivative_prod_finset,Polynomial.eval_finsetSum,Polynomial.eval_prod,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [Polynomial.derivative_add,Polynomial.derivative_X,Polynomial.derivative_C,add_zero,mul_one,Polynomial.eval_prod,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
  have hh:(0:ℚ)≤x:=by exact_mod_cast hS x hx
  have hp:(0:ℚ)<L+x:=by linarith
  rw [←Finset.mul_prod_erase S (fun y:ℤ=>L+(y:ℚ)) hx]
  field_simp <;> ring
#print axioms xing_shift_product_log_derivative
end
end Erdos287

import CompactPengKernelCellActual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
open scoped Nat
namespace Erdos287.CompactPole

/-- The derivative identity for a primitive transfers a uniform
derivative bound for the integrand to all positive derivative orders.
The primitive's zeroth-order bound is kept explicit. -/
theorem kernel_primitive_derivative_bound (F f:ℝ→ℝ) (t A R C:ℝ) (n:ℕ)
    (hderiv:deriv F = fun x=>-f x) (hC:|F t|≤C) (hAC:A≤C) (hR:1≤R)
    (hF:∀ j≤n, |iteratedDeriv j f t|≤A*R^j) :
    ∀ j≤n, |iteratedDeriv j F t|≤C*R^j := by
  intro j hj
  cases j with
  | zero => simpa using hC
  | succ j =>
    rw [iteratedDeriv_succ',hderiv,iteratedDeriv_fun_neg,abs_neg]
    calc
      _ ≤ A*R^j := hF j (by omega)
      _ ≤ C*R^j := mul_le_mul_of_nonneg_right hAC (by positivity)
      _ ≤ C*R^(j+1) := by
        have hC0:0≤C := (abs_nonneg _).trans hC
        gcongr <;> omega

/-- Product with the exponential used in the Fourier transform. -/
theorem kernel_exp_derivative_bound (F:ℝ→ℝ) (t A R:ℝ) (n:ℕ)
    (hA:0≤A) (hR:0≤R) (hF:ContDiffAt ℝ n F t)
    (hB:∀ j≤n, |iteratedDeriv j F t|≤A*R^j) :
    |iteratedDeriv n (fun x=>Real.exp x*F x) t|≤
      Real.exp t*A*(1+R)^n := by
  apply kernel_leibniz_bound Real.exp F t (Real.exp t) A 1 R n (by positivity) hA (by norm_num) hR Real.contDiff_exp.contDiffAt hF _ hB
  intro j hj
  have he := iteratedDeriv_exp_const_mul j 1
  have he' := congrFun he t
  simp at he'
  rw [he',abs_of_pos (Real.exp_pos _),one_pow,mul_one]

#print axioms kernel_primitive_derivative_bound
#print axioms kernel_exp_derivative_bound
end Erdos287.CompactPole

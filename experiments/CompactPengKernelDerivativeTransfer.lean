import CompactPengKernelAbsoluteLower
import CompactPengKernelDerivativeBudget
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
open scoped Nat
namespace Erdos287.CompactPole
set_option maxHeartbeats 1000000

/-- The tightened kernel scale obeys Peng's inverse-scale budget.
Together with the numerical derivative envelope this validates its
constant; the analytic derivative estimate is a separate input. -/
theorem tightened_derivative_budget (k:ℕ) (δ:ℝ)
    (hk:10^20≤(k:ℝ)) (hd:1/1000000≤δ)
    (hl:8000000<Real.log (k:ℝ)) :
    let h:ℝ := (99/100)*δ/((k:ℝ)*Real.log (k:ℝ))
    let m:=60*k+60
    h⁻¹≤(k:ℝ)^3 ∧
      Real.exp 2 * (2:ℝ)^(4*m) * ((m+1)!:ℕ) *
        (16*(m+1:ℕ)/h)^m ≤ (2:ℝ)^(k^3) := by
  let x:ℝ := k
  let h:ℝ := (99/100)*δ/(x*Real.log x)
  let m:=60*k+60
  have hx : 0<x := by linarith
  have he : 0<Real.log x := by linarith [hl]
  have hh : 0<h := by positivity
  have hh2 : (x^2)⁻¹<h*(1-x⁻¹) :=
    kernel_scale_gt_inv_sq x δ (by linarith) (by linarith [hl]) hd (kernel_log_scale_bound x hk)
  have hsmall : (x^2)⁻¹<h := hh2.trans_le (by
    have hi:0≤x⁻¹:=by positivity
    nlinarith [mul_nonneg hh.le hi])
  have hh3:h⁻¹≤x^3 := by
    have hi: h⁻¹ < x^2 := by
      have ha : (x^2)⁻¹>0:=by positivity
      have hi := inv_lt_inv₀ hh ha |>.2 hsmall
      simpa using hi
    have hsq:0≤x^2:=by positivity
    nlinarith [mul_nonneg hsq (show 0≤x-1 by linarith)]
  have hkN:1000≤k:=by
    exact_mod_cast (show (1000:ℝ)≤k by linarith)
  have hb := kernel_derivative_numeric_budget k hkN
  have hbR : (8:ℝ)*2^(4*m)*((m+1)!:ℕ)*((16:ℝ)*(m+1:ℕ)*x^3)^m≤(2:ℝ)^(k^3) := by
    change 8 * 2^(4*m) * (m+1)! * (16*(m+1)*k^3)^m ≤ 2^(k^3) at hb
    have hbC := (Nat.cast_le (α:=ℝ)).2 hb
    push_cast at hbC
    dsimp [x]
    convert hbC using 1 <;> push_cast <;> ring
  have hexp:Real.exp 2≤8 := by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    have hE : Real.exp 1 ≤ (14:ℝ)/5 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hP := mul_le_mul hE hE (Real.exp_pos 1).le (by norm_num : 0≤(14:ℝ)/5)
    linarith
  change h⁻¹≤x^3 ∧ _
  refine ⟨hh3,?_⟩
  calc
    _ ≤ (8:ℝ)*2^(4*m)*((m+1)!:ℕ)*((16:ℝ)*(m+1:ℕ)*x^3)^m := by
      rw [div_eq_mul_inv]
      gcongr
    _ ≤ _ := hbR

#print axioms tightened_derivative_budget
end Erdos287.CompactPole

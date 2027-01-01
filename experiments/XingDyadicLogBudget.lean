import XingOddLCMLog
import Mathlib.Analysis.Complex.ExponentialBounds
namespace Erdos287

/-- The elementary LCM bound is negligible compared with the high-frequency energy. -/
theorem xing_dyadic_log_budget (h y:ℕ) (hh:32≤h) (hy:y≤h/16) :
    Real.log (xingOddLCM (2^y):ℝ)≤(2:ℝ)^(h/4) := by
  have hY:0<(2:ℕ)^y:=by positivity
  have hlog:=xing_odd_lcm_log_bound (2^y) hY
  push_cast at hlog
  rw [Real.log_pow] at hlog
  have h2:Real.log 2≤1:=by linarith [Real.log_two_lt_d9]
  have hp:(0:ℝ)≤(2:ℝ)^y+1:=by positivity
  have hyR:(0:ℝ)≤y:=by positivity
  have hall:∀ j:ℕ,j≤2^j:=by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      have hpos:0<(2:ℕ)^j:=by positivity
      omega
  have hle:=hall y
  have hleR:(y:ℝ)≤(2:ℝ)^y:=by exact_mod_cast hle
  have hone:(1:ℝ)≤(2:ℝ)^y:=one_le_pow₀ (by norm_num : (1:ℝ)≤2)
  have hmul:((2:ℝ)^y+1)*((y:ℝ)*Real.log 2)≤
      (2:ℝ)^y*2*(2:ℝ)^y:=by
    have hfirst:(y:ℝ)*Real.log 2≤(2:ℝ)^y:=by nlinarith [mul_le_mul_of_nonneg_left h2 hyR]
    calc
      _≤((2:ℝ)^y+1)*(2:ℝ)^y:=mul_le_mul_of_nonneg_left hfirst hp
      _≤_:=by nlinarith [mul_le_mul_of_nonneg_right (show (2:ℝ)^y+1≤(2:ℝ)^y*2 by linarith) (show (0:ℝ)≤(2:ℝ)^y by positivity)]
  calc
    _≤_:=hlog.trans hmul
    _=(2:ℝ)^(2*y+1):=by rw [pow_add,pow_one,show 2*y=y+y by omega,pow_add];ring
    _≤_:=pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by omega)

#print axioms xing_dyadic_log_budget
end Erdos287

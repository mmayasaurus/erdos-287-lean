import JointLayerActualBudget
import Mathlib.Analysis.SpecialFunctions.Log.Base
open scoped BigOperators
namespace Erdos287

/-- An elementary logarithm comparison sufficient for the
explicit joint reserve constants. -/
theorem logb_two_le_sqrt_large (x:ℝ) (hx:16≤x) :
    Real.logb 2 x≤Real.sqrt x := by
  have hlog2:0<Real.log 2:=Real.log_pos (by norm_num)
  have hs:4≤Real.sqrt x:=by
    apply (Real.le_sqrt (by norm_num) (by linarith)).2
    norm_num
    exact hx
  have hsq:Real.sqrt x^2=x:=Real.sq_sqrt (by linarith)
  have h1:Real.log x=2*Real.log (Real.sqrt x):=by
    rw [←hsq,Real.log_pow]
    norm_num
  have h2:Real.log (Real.sqrt x/4)≤Real.sqrt x/4-1:=Real.log_le_sub_one_of_pos (by positivity)
  have h3:Real.log (Real.sqrt x/4)=Real.log (Real.sqrt x)-Real.log 4:=Real.log_div (by positivity) (by norm_num)
  have h4:Real.log 4=2*Real.log 2:=by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow];norm_num
  have hhalf:(1/2:ℝ)≤Real.log 2:=by
    have h:=Real.log_le_sub_one_of_pos (show (0:ℝ)<1/2 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h
    linarith
  rw [Real.logb,div_le_iff₀ hlog2,h1]
  have hh:=mul_le_mul_of_nonneg_right hhalf (show 0≤Real.sqrt x-4 by linarith)
  nlinarith

/-- Integer log count transfers to real log of the physical height. -/
theorem nat_log_height_le_real (M d:ℕ) (hd:0<d) (hM:d≤M) :
    (Nat.log 2 (M/d):ℝ)≤Real.logb 2 ((M:ℝ)/d) := by
  have hdiv0:0<M/d:=Nat.div_pos hM hd
  have hh:2^Nat.log 2 (M/d)≤M/d:=Nat.pow_log_le_self 2 hdiv0.ne'
  have hh':(2:ℝ)^Nat.log 2 (M/d)≤(M:ℝ)/d:=by
    apply (le_div_iff₀ (by positivity)).2
    exact_mod_cast (Nat.mul_le_mul_right d hh).trans (Nat.div_mul_le_self M d)
  rw [Real.logb,le_div_iff₀ (Real.log_pos (by norm_num))]
  have hlog:=Real.log_le_log (by positivity) hh'
  rwa [Real.log_pow] at hlog
#print axioms logb_two_le_sqrt_large
#print axioms nat_log_height_le_real
end Erdos287

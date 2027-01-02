import CompactPengScaleConcreteFinish
import Mathlib.Tactic
namespace Erdos287.CompactPole

theorem compact_peng_log_lower (k:ℕ) (x:ℝ) (hk:12≤k)
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x) :
    (2:ℝ)^(1024*k^8-3)≤Real.log x := by
  have hlog:=Real.log_le_log (by positivity : 0<((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)) hx
  rw [Real.log_rpow (by positivity),Real.log_pow,Nat.cast_pow,Nat.cast_ofNat] at hlog
  have h2:1/2≤Real.log 2:=by linarith [Real.log_two_gt_d9]
  have hp:1024*k^8-3+3=1024*k^8:=by
    have hk8:0<k^8:=by positivity
    omega
  have hE:(2:ℝ)^(1024*k^8)=8*(2:ℝ)^(1024*k^8-3):=by
    rw [←hp,pow_add];norm_num;ring
  rw [hE] at hlog
  nlinarith [mul_nonneg (show 0≤(2:ℝ)^(1024*k^8-3) by positivity) (show 0≤Real.log 2-1/2 by linarith)]

theorem compact_peng_small_power_payment (v:ℝ) (hv:(2:ℝ)^1000≤v) :
    v^(1/1000:ℝ)≤v/10^12 := by
  have hv0:0<v:=lt_of_lt_of_le (by positivity) hv
  have hP:(10:ℝ)^12≤v^(999/1000:ℝ):=by
    calc
      _ ≤ (2:ℝ)^40:=by norm_num
      _ = (2:ℝ)^(40:ℝ):=(Real.rpow_natCast _ _).symm
      _ ≤ (2:ℝ)^((1000:ℝ)*(999/1000)):=Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = ((2:ℝ)^1000)^(999/1000:ℝ):=Real.rpow_natCast_mul (by norm_num) _ _
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hv (by norm_num)
  have hm:=mul_le_mul_of_nonneg_right hP (Real.rpow_nonneg hv0.le (1/1000))
  rw [←Real.rpow_add hv0] at hm
  norm_num at hm
  linarith

theorem compact_peng_log_ge_thousand (k:ℕ) (x:ℝ) (hk:12≤k)
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x) :
    (2:ℝ)^1000≤Real.log x := by
  have hp:0<k^8:=by positivity
  have he:1000≤1024*k^8-3:=by omega
  exact (pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) he).trans (compact_peng_log_lower k x hk hx)

/-- Generic fixed/polylog cost payment at the improved scale.
This replaces the old threshold dependency in Cost.lean. -/
theorem compact_peng_polylog_payment (k p:ℕ) (x A:ℝ) (hk:12≤k)
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x)
    (hA:1≤A) (hlog:Real.log A≤(2:ℝ)^(3*k^6))
    (hp:p≤2^(k^8+4)) :
    A*(2+Real.log x)^p≤x^(1/10^12:ℝ) := by
  have hx0:0<x:=lt_of_lt_of_le (by positivity) hx
  have hv:=compact_peng_log_ge_thousand k x hk hx
  have hv1:1≤Real.log x:=(one_le_pow₀ (by norm_num:1≤(2:ℝ))).trans hv
  have hl:0≤Real.log (2+Real.log x):=Real.log_nonneg (by linarith only [hv1])
  have hLA:=Real.log_nonneg hA
  have hP:1≤(2:ℝ)^(k^8+4):=one_le_pow₀ (by norm_num)
  have hpR:(p:ℝ)≤(2:ℝ)^(k^8+4):=by exact_mod_cast hp
  have hC:=compact_peng_scale_from_M k (Real.log A) 0 x hk hlog (by positivity) hx
  have hL:=mul_le_mul_of_nonneg_right hpR hl
  have hA' := mul_le_mul_of_nonneg_right hP hLA
  apply Real.le_rpow_of_log_le hx0
  rw [Real.log_mul (by linarith : A≠0) (by positivity),Real.log_pow]
  have he:Real.log A+(p:ℝ)*Real.log (2+Real.log x)≤(Real.log x)^(1/1000:ℝ):=by nlinarith only [hC,hL,hA']
  have hsmall:=compact_peng_small_power_payment (Real.log x) hv
  linarith only [he,hsmall]

#print axioms compact_peng_log_lower
#print axioms compact_peng_small_power_payment
#print axioms compact_peng_polylog_payment
end Erdos287.CompactPole

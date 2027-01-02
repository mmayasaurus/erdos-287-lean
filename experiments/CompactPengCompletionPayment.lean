import CompactPengDerivativeCost
namespace Erdos287.CompactPole
set_option exponentiation.threshold 2000
/-- The stronger legacy polylog payment needed for completion:
every fixed degree up to 10^20 costs at most x^(1/10^18). -/
theorem compact_peng_regular_polylog (k J:ℕ) (x:ℝ) (hk:26≤k)
    (hJ:J≤10^20)
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x) :
    (100*Real.log x)^J≤x^(1/(10:ℝ)^18) := by
  let v:=Real.log x
  have hv:(2:ℝ)^1000≤v:=compact_peng_log_ge_thousand k x (by omega) hx
  have hv0:0<v:=lt_of_lt_of_le (by positivity) hv
  have hx0:0<x:=lt_of_lt_of_le (by positivity) hx
  have hv1:1≤v:=(one_le_pow₀ (by norm_num:1≤(2:ℝ))).trans hv
  have h100:100≤Real.sqrt v:=by
    apply (Real.le_sqrt (by norm_num) hv0.le).2
    exact (by norm_num:(100:ℝ)^2≤2^14).trans ((pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) (by norm_num:14≤1000)).trans hv)
  have hlog100:Real.log 100≤100:=Real.log_le_self (by norm_num)
  have hs:Real.log v≤2*Real.sqrt v:=by
    have h:=Real.log_le_sub_one_of_pos (show 0<Real.sqrt v from Real.sqrt_pos.2 hv0)
    have hlog:Real.log (Real.sqrt v)=Real.log v/2:=by
      rw [Real.sqrt_eq_rpow,Real.log_rpow hv0];ring
    rw [hlog] at h
    linarith only [h]
  have hj:(J:ℝ)≤10^20:=by exact_mod_cast hJ
  have hbig:(10:ℝ)^40≤Real.sqrt v:=by
    apply (Real.le_sqrt (by positivity) hv0.le).2
    exact (by norm_num:((10:ℝ)^40)^2≤2^270).trans ((pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) (by norm_num:270≤1000)).trans hv)
  have hprod:=mul_nonneg (show 0≤Real.sqrt v-10^40 by linarith only [hbig])
      (Real.sqrt_nonneg v)
  have hpay:3*10^20*Real.sqrt v≤v/(10:ℝ)^18:=by
    nlinarith only [hprod,Real.sq_sqrt hv0.le,Real.sqrt_nonneg v]
  apply Real.le_rpow_of_log_le hx0
  rw [Real.log_pow,Real.log_mul (by norm_num:(100:ℝ)≠0) hv0.ne']
  change (J:ℝ)*(Real.log 100+Real.log v)≤(1/(10:ℝ)^18)*v
  rw [one_div,inv_mul_eq_div]
  have hsum:Real.log 100+Real.log v≤3*Real.sqrt v:=by linarith only [hlog100,h100,hs,Real.sqrt_nonneg v]
  calc
    _≤(J:ℝ)*(3*Real.sqrt v):=mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
    _≤3*10^20*Real.sqrt v:=by nlinarith only [mul_le_mul_of_nonneg_right hj (Real.sqrt_nonneg v)]
    _≤_:=hpay
#print axioms compact_peng_regular_polylog
end Erdos287.CompactPole

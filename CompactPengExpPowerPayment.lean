import CompactPengBadPrimeBudget
namespace Erdos287.CompactPole
/-- The stretched-exponential error payments do not depend on the
larger old scale, and hold at the reduced quarter-scale. -/
theorem compact_peng_rpow_le_tau (v a:ℝ) (hv:(2:ℝ)^1000≤v) (ha:a≤1/2) :
    v^a≤(1/10000000:ℝ)*v := by
  have hv0:0<v:=lt_of_lt_of_le (by positivity) hv
  have hv1:1≤v:=(one_le_pow₀ (by norm_num:1≤(2:ℝ))).trans hv
  have hs: (10000000:ℝ)≤v^(1/2:ℝ):=by
    calc
      _≤(2:ℝ)^24:=by norm_num
      _≤(2:ℝ)^500:=pow_le_pow_right₀ (by norm_num) (by norm_num)
      _=(2:ℝ)^((1000:ℝ)*(1/2)):=by rw [show (1000:ℝ)*(1/2)=((500:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      _=((2:ℝ)^1000)^(1/2:ℝ):=Real.rpow_natCast_mul (by norm_num) _ _
      _≤_:=Real.rpow_le_rpow (by positivity) hv (by norm_num)
  have hm:=mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hv0.le (1/2))
  rw [←Real.rpow_add hv0] at hm
  norm_num at hm
  have hp:=Real.rpow_le_rpow_of_exponent_le hv1 ha
  linarith

theorem compact_peng_typeI_at_scale (k:ℕ) (x:ℝ) (hk:26≤k)
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x) :
    Real.exp (-(1/10000000:ℝ)*Real.log x/4)≤Real.exp (-((Real.log x)^(1/30:ℝ))/4) := by
  apply Real.exp_le_exp.mpr
  linarith [compact_peng_rpow_le_tau (Real.log x) (1/30) (compact_peng_log_ge_thousand k x (by omega) hx) (by norm_num)]

theorem compact_peng_typeII_at_scale (k:ℕ) (x:ℝ) (hk:26≤k)
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x) :
    Real.exp (-(1/10000000:ℝ)*Real.log x/4)≤Real.exp (-((Real.log x)^(1/16:ℝ))/40) := by
  have h:=compact_peng_log_ge_thousand k x (by omega) hx
  have h0:0≤Real.log x:=le_trans (by positivity) h
  apply Real.exp_le_exp.mpr
  have hs:=compact_peng_rpow_le_tau (Real.log x) (1/16) h (by norm_num)
  have hn:=Real.rpow_nonneg h0 (1/16:ℝ)
  calc
    _ ≤ -((Real.log x)^(1/16:ℝ))/4:=by linarith only [hs]
    _ ≤ _:=by linarith only [hn]
#print axioms compact_peng_typeI_at_scale
#print axioms compact_peng_typeII_at_scale
end Erdos287.CompactPole

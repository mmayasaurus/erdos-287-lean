import PrimeHoleVariableBand
open Filter
open scoped Topology BigOperators
namespace Erdos287
theorem eventual_fixed_polynomial_band_log (t:ℕ):
    ∀ᶠ n:ℕ in atTop,∀ W:ℕ,1<W→W≤n^t→ Real.log (2*(W:ℝ))^3≤n := by
  have hlog:=isLittleO_log_rpow_rpow_atTop (1:ℝ) (show (0:ℝ)<1/4 by norm_num)
  have hbase:(fun x:ℝ=>Real.log x)=o[atTop](fun x:ℝ=>x^(1/4:ℝ)):=by simpa using hlog
  have hs:=hbase.bound (show (0:ℝ)<1/((t:ℝ)+1) by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hs,eventually_ge_atTop (2:ℕ)] with n hn hn2
  intro W hW hWt
  have hnR:(2:ℝ)≤n:=by exact_mod_cast hn2
  have hn0:0<(n:ℝ):=by linarith
  have hW0:0<(W:ℝ):=by exact_mod_cast (show 0<W by omega)
  have hW1:1<(W:ℝ):=by exact_mod_cast hW
  have hln:0≤Real.log (n:ℝ):=Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg hln,Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)] at hn
  have hln' : ((t:ℝ)+1)*Real.log (n:ℝ)≤(n:ℝ)^(1/4:ℝ):=by
    rw [mul_comm]
    apply (le_div_iff₀ (show 0<(t:ℝ)+1 by positivity)).mp
    rw [mul_comm,← mul_div_assoc,mul_one] at hn
    simpa [mul_comm] using hn
  have hupper:Real.log (2*(W:ℝ))≤((t:ℝ)+1)*Real.log (n:ℝ):=by
    rw [Real.log_mul (by norm_num) hW0.ne']
    have h1:=Real.log_le_log (by norm_num:0<(2:ℝ)) hnR
    have h2:=Real.log_le_log hW0 (show (W:ℝ)≤(n:ℝ)^t by exact_mod_cast hWt)
    rw [Real.log_pow] at h2
    linarith
  have hp:=pow_le_pow_left₀ (Real.log_nonneg (by linarith:1≤2*(W:ℝ))) (hupper.trans hln') 3
  rw [show ((n:ℝ)^(1/4:ℝ))^3=(n:ℝ)^(3/4:ℝ) by rw [←Real.rpow_natCast,←Real.rpow_mul hn0.le];norm_num] at hp
  exact hp.trans (by simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤n by linarith) (show 3/4≤(1:ℝ) by norm_num))
#print axioms eventual_fixed_polynomial_band_log
end Erdos287

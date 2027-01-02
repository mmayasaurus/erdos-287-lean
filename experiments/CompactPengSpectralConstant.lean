import CompactPengRootQuarter
namespace Erdos287.CompactPole
set_option maxRecDepth 50000
set_option maxHeartbeats 0
/-- Fixed spectral constant from Peng's Threshold/Basic.lean. -/
noncomputable def compactSpectralConstant : ℝ := (2:ℝ)^((2:ℝ)^(10^24:ℕ))
attribute [local irreducible] compactSpectralConstant

/-- The actual fixed spectral constant is absorbed at the candidate
smaller scale without requiring the legacy M0 threshold. -/
theorem compact_peng_actual_spectral_payment (k:ℕ) (x:ℝ)
    (hk:10^6≤k)
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x) :
    compactSpectralConstant≤x^(1/(10:ℝ)^18) := by
  have hx0:0<x:=lt_of_lt_of_le (by positivity) hx
  have hv:=compact_peng_log_lower k x (by omega) hx
  have hk8 : 10^48≤k^8 := by
    exact (by norm_num:10^48≤(10^6:ℕ)^8).trans (Nat.pow_le_pow_left hk 8)
  have hE:10^24+60≤1024*k^8-3:=by omega
  have hC:(2:ℝ)^(10^24:ℕ)*2^60≤Real.log x:=by
    rw [←pow_add]
    exact (pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) hE).trans hv
  have hC' : (2:ℝ)^(10^24:ℕ)*(10:ℝ)^18≤Real.log x:=
    (mul_le_mul_of_nonneg_left (by norm_num:(10:ℝ)^18≤2^60) (by positivity)).trans hC
  have hlog2:Real.log 2≤1:=by linarith [Real.log_le_sub_one_of_pos (by norm_num:0<(2:ℝ))]
  have hlog:Real.log compactSpectralConstant≤(2:ℝ)^(10^24:ℕ):=by
    unfold compactSpectralConstant
    rw [Real.log_rpow (by norm_num:0<(2:ℝ))]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog2 (by positivity:0≤(2:ℝ)^(10^24:ℕ))
  apply Real.le_rpow_of_log_le hx0
  apply hlog.trans
  rw [one_div,mul_comm]
  exact (le_div_iff₀ (by norm_num:0<(10:ℝ)^18)).2 hC'
#print axioms compact_peng_actual_spectral_payment
end Erdos287.CompactPole

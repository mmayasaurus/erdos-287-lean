import CompactPengEulerBudget
namespace Erdos287.CompactPole
/-- Directly pay the scalar Euler error from the reduced quarter-scale,
rather than requiring a separate logarithmic lower bound. -/
theorem compact_peng_euler_at_scale (k:ℕ) (x C:ℝ) (hk:26≤k)
    (hC:C≤(2:ℝ)^(k^6))
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x) :
    (2:ℝ)^(k^6)*
      (((2:ℝ)^(2*k^6))⁻¹+
        (1+Real.log ((2:ℝ)^(2*k^6))+C)*(Real.log x)^(-(2/3:ℝ))+
        (Real.log x)^(-(1/3:ℝ))+(Real.log x)⁻¹)≤(1/10000000000:ℝ)/(k:ℝ)^(4*k) := by
  have h := compact_peng_log_lower k x (by omega) hx
  have hpow : k^6≤k^8 := Nat.pow_le_pow_right (by omega) (by omega)
  have hp: 0<k^8:=by positivity
  have hexp:6*k^6≤1024*k^8-3:=by omega
  exact compact_peng_euler_scalar k (Real.log x) C hk hC
    ((pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) hexp).trans h)
#print axioms compact_peng_euler_at_scale
end Erdos287.CompactPole

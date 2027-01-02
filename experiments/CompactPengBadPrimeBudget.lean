import CompactPengEulerScale
namespace Erdos287.CompactPole
/-- Discharge the Euler logarithmic loss directly from the
template modulus bound, rather than an independent assumption.
Adapted from Peng's EulerFactors/Threshold.lean. -/
theorem compact_peng_bad_prime_log (k:ℕ) (D:ℝ) (hk:26≤k)
    (hD:0<D) (hDb:D≤(2:ℝ)^(k^10)) : Real.log D≤(2:ℝ)^(k^6) := by
  have hlog := Real.log_le_log hD hDb
  rw [Real.log_pow] at hlog
  have hk5 : 10≤k^5 := (by norm_num : 10≤2^5).trans (Nat.pow_le_pow_left (by omega) _)
  have he:10*k≤k^6:=by nlinarith [show k^5*k=k^6 by ring]
  have hpoly:k^10≤2^(k^6):=by
    calc
      _≤(2^k)^10:=Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _=2^(k*10):=by rw [←pow_mul]
      _≤_:=Nat.pow_le_pow_right (by norm_num) (by omega)
  have hR:((k^10:ℕ):ℝ)≤(2:ℝ)^(k^6):=by exact_mod_cast hpoly
  have hlog2:Real.log 2≤1:=by linarith [Real.log_le_sub_one_of_pos (by norm_num:0<(2:ℝ))]
  exact hlog.trans ((mul_le_of_le_one_right (by positivity) hlog2).trans hR)

theorem compact_peng_euler_bad_prime_at_scale (k:ℕ) (x D:ℝ) (hk:26≤k) (hD:0<D)
    (hDb:D≤(2:ℝ)^(k^10))
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x) :
    (2:ℝ)^(k^6)*
      (((2:ℝ)^(2*k^6))⁻¹+
        (1+Real.log ((2:ℝ)^(2*k^6))+Real.log D)*(Real.log x)^(-(2/3:ℝ))+
        (Real.log x)^(-(1/3:ℝ))+(Real.log x)⁻¹)≤(1/10000000000:ℝ)/(k:ℝ)^(4*k) :=
  compact_peng_euler_at_scale k x (Real.log D) hk (compact_peng_bad_prime_log k D hk hD hDb) hx
#print axioms compact_peng_euler_bad_prime_at_scale
end Erdos287.CompactPole

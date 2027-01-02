import CompactPengBadPrimeBudget
import CompactPengJointNormalization
namespace Erdos287.CompactPole
set_option maxHeartbeats 0

/-- The two analytic small-joint estimates have different coefficient
sizes; both fit the same reduced Euler budget. This isolates the
actual low-frequency weighted error and high-frequency tail constants
in Peng's SmallJointMainTerm.lean. -/
theorem compact_peng_small_joint_euler_coefficients (k:ℕ) (hk:26≤k) :
    (10000:ℝ)*(k:ℝ)^2*(2:ℝ)^(k^5+2*k^3)≤(2:ℝ)^(k^6) ∧
    (2:ℝ)^(k^5+2*k^3+12*k+4)+(2:ℝ)^(k^5+2*k^3)≤(2:ℝ)^(k^6) := by
  have hk25:k^2≤k^5:=Nat.pow_le_pow_right (by omega) (by norm_num)
  have hk35:k^3≤k^5:=Nat.pow_le_pow_right (by omega) (by norm_num)
  have hlin:12*k+5≤k^5:=(by nlinarith:12*k+5≤k^2).trans hk25
  have hexp:k^5+2*k^3+12*k+4+1≤k^6:=by
    have hm:=Nat.mul_le_mul_right (k^5) (show 4≤k by omega)
    nlinarith [show k*k^5=k^6 by ring]
  have hpoly:10000*k^2≤2^(12*k+4):=by
    calc
      _≤2^14*(2^k)^2:=Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _=2^(14+2*k):=by rw [←pow_mul,←pow_add];congr 1;omega
      _≤_:=Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpoly':(10000:ℝ)*(k:ℝ)^2≤(2:ℝ)^(12*k+4):=by exact_mod_cast hpoly
  constructor
  · calc
      _≤(2:ℝ)^(12*k+4)*(2:ℝ)^(k^5+2*k^3):=mul_le_mul_of_nonneg_right hpoly' (by positivity)
      _=(2:ℝ)^(k^5+2*k^3+12*k+4):=by rw [←pow_add];congr 1;omega
      _≤_:=pow_le_pow_right₀ (by norm_num) (by omega)
  · calc
      _≤(2:ℝ)^(k^5+2*k^3+12*k+4)+(2:ℝ)^(k^5+2*k^3+12*k+4):=
        add_le_add le_rfl (pow_le_pow_right₀ (by norm_num) (by omega))
      _=(2:ℝ)^(k^5+2*k^3+12*k+4+1):=by rw [pow_succ];ring
      _≤_:=pow_le_pow_right₀ (by norm_num) hexp

/-- Exact low/high-frequency envelope: the integral error is paid at
the smaller scale if the original analytic reduction establishes this
envelope. This theorem does not assume the desired final moment bound. -/
theorem compact_peng_small_joint_euler_join (k:ℕ) (x D J:ℝ)
    (hk:26≤k) (hD:1≤D) (hDb:D≤(2:ℝ)^(k^10))
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x)
    (hJ:J≤10000*(k:ℝ)^2*(2:ℝ)^(k^5+2*k^3)*
      (((2:ℝ)^(2*k^6))⁻¹+
      (1+Real.log ((2:ℝ)^(2*k^6))+Real.log D)*(Real.log x)^(-(2/3:ℝ))+
      (Real.log x)^(-(1/3:ℝ)))+
      ((2:ℝ)^(k^5+2*k^3+12*k+4)+(2:ℝ)^(k^5+2*k^3))*(Real.log x)⁻¹) :
    J≤(1/10000000000:ℝ)/(k:ℝ)^(4*k) := by
  have hv0:0<Real.log x:=lt_of_lt_of_le (by positivity) (compact_peng_log_ge_thousand k x (by omega) hx)
  have hlogD:0≤Real.log D:=Real.log_nonneg hD
  have hlogU:0≤Real.log ((2:ℝ)^(2*k^6)):=Real.log_nonneg (one_le_pow₀ (by norm_num))
  have hA:0≤((2:ℝ)^(2*k^6))⁻¹+
      (1+Real.log ((2:ℝ)^(2*k^6))+Real.log D)*(Real.log x)^(-(2/3:ℝ))+
      (Real.log x)^(-(1/3:ℝ)):=by positivity
  obtain ⟨hl,hh⟩:=compact_peng_small_joint_euler_coefficients k hk
  have hE:=compact_peng_euler_bad_prime_at_scale k x D hk (by linarith only [hD]) hDb hx
  apply hJ.trans
  have h1:=mul_le_mul_of_nonneg_right hl hA
  have h2:=mul_le_mul_of_nonneg_right hh (inv_nonneg.mpr hv0.le)
  nlinarith only [h1,h2,hE]
#print axioms compact_peng_small_joint_euler_coefficients
#print axioms compact_peng_small_joint_euler_join
end Erdos287.CompactPole

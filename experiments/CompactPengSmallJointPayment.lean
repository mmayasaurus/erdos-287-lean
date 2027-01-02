import CompactPengMomentArithmeticJoin
namespace Erdos287.CompactPole
set_option maxHeartbeats 0

/-- Small-joint marked coefficients have a slightly larger support than
the ordinary one-prime coefficients. Pay the resulting squared mass. -/
theorem compact_peng_small_joint_coeff_mass (k:ℕ) (x A:ℝ) (hk:26≤k)
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x)
    (hA0:0≤A) (hA:A≤x^(1/1000:ℝ)*(1+Real.log x)^(k-1)) :
    A^2≤x^(3/1000:ℝ) := by
  have hx0:0<x:=lt_of_lt_of_le (by positivity) hx
  have h:=pow_le_pow_left₀ hA0 hA 2
  rw [mul_pow,←pow_mul,Nat.mul_comm (k-1) 2,←Real.rpow_mul_natCast hx0.le] at h
  apply h.trans
  calc
    _≤x^((1/1000:ℝ)*2)*x^(1/1000:ℝ):=
      mul_le_mul_of_nonneg_left (compact_peng_single_log_loss k x hk hx) (by positivity)
    _=_:=by rw [←Real.rpow_add hx0];norm_num

/-- Actual small-joint normalized rounding budget with the five extra
logarithmic powers from Peng's SmallJointFinite.lean. -/
theorem compact_peng_small_joint_rounding (k D:ℕ) (x L I Z:ℝ)
    (hk:10^6≤k) (hD:0<D) (hDb:D≤2^(k^10))
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x)
    (hL:x/1000≤L) (hZ:0<Z)
    (hZb:Z≤(compactPreSieveModulus (2^(2*k^6)) D:ℝ)*(Real.log x)^(k+5))
    (hI:1/(k:ℝ)^(4*k)≤I) :
    x^(98/100:ℝ)*Z≤L*I/1000000 := by
  have hx0:0<x:=lt_of_lt_of_le (by positivity) hx
  have hx1:1≤x:=by linarith only [compact_peng_inner_ge k x (by omega) hx]
  have hv:1≤Real.log x:=(one_le_pow₀ (by norm_num:1≤(2:ℝ))).trans
    (compact_peng_log_ge_thousand k x (by omega) hx)
  have hv0:0<Real.log x:=by linarith only [hv]
  have hk0:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have hI':1≤(k:ℝ)^(4*k)*I:=by
    simpa only [mul_comm] using (div_le_iff₀ (pow_pos hk0 _)).mp hI
  have hIp:0<I:=(by positivity:0<1/(k:ℝ)^(4*k)).trans_le hI
  have hlog5:(Real.log x)^5≤x^(1/1000:ℝ):=
    ((pow_le_pow_left₀ hv0.le (by linarith : Real.log x≤1+Real.log x) 5).trans
      (pow_le_pow_right₀ (by linarith only [hv]:1≤1+Real.log x) (by omega:5≤2*(k-1)))).trans
      (compact_peng_single_log_loss k x (by omega) hx)
  have hf:=compact_peng_zero_fixed_loss k D x hk hD hDb hx
  have hf5: (1000000000:ℝ)*(compactPreSieveModulus (2^(2*k^6)) D:ℝ)*(k:ℝ)^(4*k)*(Real.log x)^(k+5)≤x^(3/1000:ℝ):=by
    have h:=mul_le_mul hf hlog5 (by positivity) (by positivity)
    rw [←Real.rpow_add hx0] at h
    norm_num at h
    rw [pow_add]
    convert h using 1 <;> ring
  have hp:x^(98/100:ℝ)*x^(3/1000:ℝ)≤x:=by
    rw [←Real.rpow_add hx0]
    exact (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans_eq (Real.rpow_one x)
  have hb:x^(98/100:ℝ)*Z*(k:ℝ)^(4*k)≤L/1000000:=by
    have hm:=mul_le_mul_of_nonneg_left hf5 (Real.rpow_nonneg hx0.le (98/100:ℝ))
    have hz:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZb (Real.rpow_nonneg hx0.le (98/100:ℝ))) (pow_nonneg hk0.le (4*k))
    nlinarith only [hm,hp,hz,hL]
  have hm:=mul_le_mul_of_nonneg_left hI' (mul_nonneg (Real.rpow_nonneg hx0.le (98/100:ℝ)) hZ.le)
  have hb':=mul_le_mul_of_nonneg_right hb hIp.le
  nlinarith only [hm,hb']

/-- Assemble the small-joint normalized main and rounding errors once
the two underlying analytic identities have been supplied. -/
theorem compact_peng_small_joint_normalized (k D:ℕ) (x L I Z S M:ℝ)
    (hk:10^6≤k) (hD:0<D) (hDb:D≤2^(k^10))
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x)
    (hL:x/1000≤L) (hZ:0<Z)
    (hZb:Z≤(compactPreSieveModulus (2^(2*k^6)) D:ℝ)*(Real.log x)^(k+5))
    (hI:1/(k:ℝ)^(4*k)≤I)
    (hround:|S-L*M|≤x^(98/100:ℝ))
    (hmain:|Z*M-I|≤I/10000000000) :
    |Z*S-L*I|≤(2/1000000:ℝ)*L*I := by
  have hx0:0<x:=lt_of_lt_of_le (by positivity) hx
  have hL0:0<L:=by linarith only [hx0,hL]
  have hk0:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have hI0:0<I:=(by positivity:0<1/(k:ℝ)^(4*k)).trans_le hI
  have hp:=compact_peng_small_joint_rounding k D x L I Z hk hD hDb hx hL hZ hZb hI
  calc
    _=|Z*(S-L*M)+L*(Z*M-I)|:=by congr 1;ring
    _≤|Z*(S-L*M)|+|L*(Z*M-I)|:=abs_add_le _ _
    _=Z*|S-L*M|+L*|Z*M-I|:=by rw [abs_mul,abs_mul,abs_of_pos hZ,abs_of_pos hL0]
    _≤Z*x^(98/100:ℝ)+L*(I/10000000000):=
      add_le_add (mul_le_mul_of_nonneg_left hround hZ.le) (mul_le_mul_of_nonneg_left hmain hL0.le)
    _≤_:=by nlinarith only [hp,mul_nonneg hL0.le hI0.le]
#print axioms compact_peng_small_joint_coeff_mass
#print axioms compact_peng_small_joint_rounding
#print axioms compact_peng_small_joint_normalized
end Erdos287.CompactPole

import CompactPengSingleArithmetic
namespace Erdos287.CompactPole
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

/-- Pay the full variable logarithmic loss, not merely the fixed-degree
polylog powers. Adapted from Peng's Moments145/ZeroRounding.lean. -/
theorem compact_peng_single_log_loss (k:ℕ) (x:ℝ) (hk:26≤k)
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x) :
    (1+Real.log x)^(2*(k-1))≤x^(1/1000:ℝ) := by
  have hx0:0<x:=lt_of_lt_of_le (by positivity) hx
  let v:=Real.log x
  have hvbig:=compact_peng_log_ge_thousand k x (by omega) hx
  have hv:1≤v:=(one_le_pow₀ (by norm_num:1≤(2:ℝ))).trans hvbig
  have hv0:0<v:=by linarith only [hv]
  have hk8:k≤k^8:=by simpa using Nat.pow_le_pow_right (by omega:0<k) (by norm_num:1≤8)
  have horder:((2*(k-1):ℕ):ℝ)≤(2:ℝ)^(k^8+4):=by
    exact_mod_cast (calc
      2*(k-1)≤2*2^k:=by have h:k≤2^k:=Nat.lt_two_pow_self.le;omega
      _=2^(k+1):=by rw [pow_succ,Nat.mul_comm]
      _≤2^(k^8+4):=Nat.pow_le_pow_right (by norm_num) (by omega))
  have hlog0:0≤Real.log (1+v):=Real.log_nonneg (by linarith only [hv])
  have hlog:Real.log (1+v)≤Real.log (2+v):=Real.log_le_log (by linarith only [hv]) (by linarith)
  have hs:=compact_peng_scale_from_M k 0 0 x (by omega) (by positivity) (by positivity) hx
  have hsmall:Real.log ((1+v)^(2*(k-1)))≤v^(1/1000:ℝ):=by
    rw [Real.log_pow]
    calc
      _≤(2:ℝ)^(k^8+4)*Real.log (1+v):=mul_le_mul_of_nonneg_right horder hlog0
      _≤(2:ℝ)^(k^8+4)*(0+0+Real.log (2+v)):=by gcongr <;> linarith
      _≤_:=hs
  have hv20:(1000:ℝ)^2≤v:=(by norm_num:(1000:ℝ)^2≤2^1000).trans hvbig
  have hroot:1000≤Real.sqrt v:=by
    have h:=Real.sqrt_le_sqrt hv20;norm_num at h;exact h
  have hpay:v^(1/1000:ℝ)≤v/1000:=by
    calc
      _≤Real.sqrt v:=by rw [Real.sqrt_eq_rpow];exact Real.rpow_le_rpow_of_exponent_le hv (by norm_num)
      _≤_:=by nlinarith [Real.sq_sqrt hv0.le,mul_nonneg (Real.sqrt_nonneg v) (sub_nonneg.mpr hroot)]
  apply Real.le_rpow_of_log_le hx0
  change Real.log ((1+v)^(2*(k-1)))≤(1/1000:ℝ)*v
  linarith only [hsmall,hpay]

/-- The actual coefficient mass square budget follows from the usual L1
bound, with its dependence on the sieve dimension retained. -/
theorem compact_peng_single_coefficient_mass (k:ℕ) (x A:ℝ) (hk:26≤k)
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x)
    (hA0:0≤A) (hA:A≤x^(1/1000000:ℝ)*(1+Real.log x)^(k-1)) :
    A^2≤x^(1/500:ℝ) := by
  have hx0:0<x:=lt_of_lt_of_le (by positivity) hx
  have hx1:1≤x:=by linarith only [compact_peng_inner_ge k x hk hx]
  have h:=pow_le_pow_left₀ hA0 hA 2
  rw [mul_pow,←pow_mul, Nat.mul_comm (k-1) 2,←Real.rpow_mul_natCast hx0.le] at h
  apply h.trans
  calc
    _≤x^((1/1000000:ℝ)*2)*x^(1/1000:ℝ):=
      mul_le_mul_of_nonneg_left (compact_peng_single_log_loss k x hk hx) (by positivity)
    _≤_:=by
      rw [←Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
#print axioms compact_peng_single_log_loss
#print axioms compact_peng_single_coefficient_mass
end Erdos287.CompactPole

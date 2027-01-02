import CompactPengSingleLogLoss
namespace Erdos287.CompactPole
set_option maxRecDepth 50000
set_option maxHeartbeats 0

/-- Pay the per-progression main-term error majorant from
Peng's Moments145/Analytic/Single/Budget.lean at the reduced scale. -/
theorem compact_peng_prime_progression_payment (k D:ℕ) (x T:ℝ)
    (hk:10^6≤k) (hD:0<D) (hDb:D≤2^(k^10))
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x)
    (hT:1≤T) (hTx:T≤x^(1001/1000:ℝ)) :
    (10000000000000:ℝ)*T^(31/32:ℝ)*(1+Real.log T)^2≤x^(972/1000:ℝ) := by
  have hx0:0<x:=lt_of_lt_of_le (by positivity) hx
  have hx1:1≤x:=by linarith only [compact_peng_inner_ge k x (by omega) hx]
  have hv:1≤Real.log x:=(one_le_pow₀ (by norm_num:1≤(2:ℝ))).trans
    (compact_peng_log_ge_thousand k x (by omega) hx)
  have hconst: (40000000000000:ℝ)≤x^(1/1000:ℝ):=
    (compact_peng_actual_arithmetic_scales k D x hk hD hDb hx).2.2
  have hlogT:Real.log T≤2*Real.log x:=by
    have ht:=Real.log_le_log (by linarith only [hT]:0<T) hTx
    rw [Real.log_rpow hx0] at ht
    linarith only [ht,hv]
  have hlogs:(1+Real.log T)^2≤4*(1+Real.log x)^2:=by
    have ht:=Real.log_nonneg hT
    have hb:1+Real.log T≤2*(1+Real.log x):=by linarith only [hlogT]
    have h:=pow_le_pow_left₀ (by linarith only [ht]:0≤1+Real.log T) hb 2
    convert h using 1 <;> ring
  have hp:T^(31/32:ℝ)≤x^(970/1000:ℝ):=by
    calc
      _≤(x^(1001/1000:ℝ))^(31/32:ℝ):=Real.rpow_le_rpow (by linarith only [hT]) hTx (by norm_num)
      _=x^((1001/1000:ℝ)*(31/32)):=(Real.rpow_mul hx0.le _ _).symm
      _≤_:=Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hlogbudget:(1+Real.log x)^2≤x^(1/1000:ℝ):=
    (pow_le_pow_right₀ (by linarith only [hv]:1≤1+Real.log x) (by omega:2≤2*(k-1))).trans
      (compact_peng_single_log_loss k x (by omega) hx)
  calc
    _≤40000000000000*x^(970/1000:ℝ)*(1+Real.log x)^2:=by
      have hm:=mul_le_mul hp hlogs (sq_nonneg _) (Real.rpow_nonneg hx0.le (970/1000:ℝ))
      nlinarith only [hm]
    _≤x^(1/1000:ℝ)*x^(970/1000:ℝ)*x^(1/1000:ℝ):=
      mul_le_mul (mul_le_mul_of_nonneg_right hconst (by positivity)) hlogbudget (by positivity) (by positivity)
    _=_:=by rw [←Real.rpow_add hx0,←Real.rpow_add hx0];norm_num

/-- Combined endpoint errors and the square coefficient bound yield the
one-prime absolute error budget, under the actual progression majorant. -/
theorem compact_peng_prime_moment_arithmetic_error (k D:ℕ) (x T A E:ℝ)
    (hk:10^6≤k) (hD:0<D) (hDb:D≤2^(k^10))
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x)
    (hT:1≤T) (hTx:T≤x^(1001/1000:ℝ))
    (hA0:0≤A) (hA:A≤x^(1/1000000:ℝ)*(1+Real.log x)^(k-1))
    (hE:E≤2*(10000000000000:ℝ)*T^(31/32:ℝ)*(1+Real.log T)^2*A^2) :
    E≤x^(98/100:ℝ) := by
  have hx0:0<x:=lt_of_lt_of_le (by positivity) hx
  have hx1:1≤x:=by linarith only [compact_peng_inner_ge k x (by omega) hx]
  have hP:=compact_peng_prime_progression_payment k D x T hk hD hDb hx hT hTx
  have hA':=compact_peng_single_coefficient_mass k x A (by omega) hx hA0 hA
  have htwo:(2:ℝ)≤x^(1/1000:ℝ):=
    (by norm_num:(2:ℝ)≤40000000000000).trans
      (compact_peng_actual_arithmetic_scales k D x hk hD hDb hx).2.2
  apply hE.trans
  calc
    _ = 2*((10000000000000:ℝ)*T^(31/32:ℝ)*(1+Real.log T)^2)*A^2:=by ring
    _≤x^(1/1000:ℝ)*x^(972/1000:ℝ)*x^(1/500:ℝ):=by gcongr
    _≤_:=by rw [←Real.rpow_add hx0,←Real.rpow_add hx0];exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
#print axioms compact_peng_prime_progression_payment
#print axioms compact_peng_prime_moment_arithmetic_error
end Erdos287.CompactPole

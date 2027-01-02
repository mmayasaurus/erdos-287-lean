import CompactPengPrimeProgressionPayment
namespace Erdos287.CompactPole
set_option maxHeartbeats 0

/-- The two endpoint error bounds may be used separately: the left and
right prime arguments need not coincide. -/
theorem compact_peng_two_endpoint_prime_error (k D:ℕ) (x T₁ T₂ A E:ℝ)
    (hk:10^6≤k) (hD:0<D) (hDb:D≤2^(k^10))
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x)
    (hT₁:1≤T₁) (hTx₁:T₁≤x^(1001/1000:ℝ))
    (hT₂:1≤T₂) (hTx₂:T₂≤x^(1001/1000:ℝ))
    (hA0:0≤A) (hA:A≤x^(1/1000000:ℝ)*(1+Real.log x)^(k-1))
    (hE:E≤((10000000000000:ℝ)*T₁^(31/32:ℝ)*(1+Real.log T₁)^2+
       (10000000000000:ℝ)*T₂^(31/32:ℝ)*(1+Real.log T₂)^2)*A^2) :
    E≤x^(975/1000:ℝ) := by
  have hx0:0<x:=lt_of_lt_of_le (by positivity) hx
  have hP₁:=compact_peng_prime_progression_payment k D x T₁ hk hD hDb hx hT₁ hTx₁
  have hP₂:=compact_peng_prime_progression_payment k D x T₂ hk hD hDb hx hT₂ hTx₂
  have hA':=compact_peng_single_coefficient_mass k x A (by omega) hx hA0 hA
  have htwo:(2:ℝ)≤x^(1/1000:ℝ):=
    (by norm_num:(2:ℝ)≤40000000000000).trans
      (compact_peng_actual_arithmetic_scales k D x hk hD hDb hx).2.2
  have hsum: (10000000000000:ℝ)*T₁^(31/32:ℝ)*(1+Real.log T₁)^2+
       (10000000000000:ℝ)*T₂^(31/32:ℝ)*(1+Real.log T₂)^2≤x^(973/1000:ℝ):=by
    calc
      _≤2*x^(972/1000:ℝ):=by linarith only [hP₁,hP₂]
      _≤x^(1/1000:ℝ)*x^(972/1000:ℝ):=mul_le_mul_of_nonneg_right htwo (by positivity)
      _=_:=by rw [←Real.rpow_add hx0];norm_num
  apply hE.trans
  calc
    _≤x^(973/1000:ℝ)*x^(1/500:ℝ):=
      mul_le_mul hsum hA' (sq_nonneg A) (Real.rpow_nonneg hx0.le _)
    _=_:=by rw [←Real.rpow_add hx0];norm_num

/-- Combine the kernel main-term tolerance and the already proved zero
moment rounding payment. The analytic kernel tolerance remains explicit. -/
theorem compact_peng_zero_moment_relative (k D:ℕ) (x L I Z S M:ℝ)
    (hk:10^6≤k) (hD:0<D) (hDb:D≤2^(k^10))
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x)
    (hL:x/1000≤L) (hZ:0<Z)
    (hZb:Z≤(compactPreSieveModulus (2^(2*k^6)) D:ℝ)*(Real.log x)^k)
    (hI:1/(k:ℝ)^(4*k)≤I)
    (hround:|S-L*M|≤x^(1/100:ℝ))
    (hmain:|Z*M-I|≤I/10000000000) :
    0<L*I/Z ∧
      |S-L*I/Z|≤(1/100000:ℝ)*(L*I/Z) ∧
      0<S := by
  have hx0:0<x:=lt_of_lt_of_le (by positivity) hx
  have hL0:0<L:=by linarith only [hx0,hL]
  have hk0:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have hI0:0<I:=(by positivity:0<1/(k:ℝ)^(4*k)).trans_le hI
  have hR:0<L*I/Z:=by positivity
  have hr:=hround.trans (compact_peng_zero_rounding_payment k D x L I Z hk hD hDb hx hL hZ hZb hI)
  have hm:|L*M-L*I/Z|≤(L*I/Z)/10000000000:=by
    have he:L*M-L*I/Z=(L/Z)*(Z*M-I):=by field_simp [hZ.ne']
    rw [he,abs_mul,abs_of_nonneg (div_nonneg hL0.le hZ.le)]
    calc
      _≤(L/Z)*(I/10000000000):=mul_le_mul_of_nonneg_left hmain (div_nonneg hL0.le hZ.le)
      _=_:=by ring
  have ht:|S-L*I/Z|≤|S-L*M|+|L*M-L*I/Z|:=by
    simpa only [sub_add_sub_cancel] using abs_add_le (S-L*M) (L*M-L*I/Z)
  have ha:|S-L*I/Z|≤(1/100000:ℝ)*(L*I/Z):=by linarith only [ht,hr,hm,hR]
  have hS:0<S:=by have h:= (abs_le.mp ha).1;linarith only [h,hR]
  exact ⟨hR,ha,hS⟩
#print axioms compact_peng_two_endpoint_prime_error
#print axioms compact_peng_zero_moment_relative
end Erdos287.CompactPole

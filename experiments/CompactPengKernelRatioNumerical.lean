import Mathlib.Tactic
namespace Erdos287.CompactPole
/-- For k ≥ 10^12 and log k ≥ 1, the expansion factor
log(k+1)/log k is at most 1+10⁻¹². -/
theorem log_ratio_upper (k:ℝ) (hk:10^12≤k) (hl:1≤Real.log k) :
    Real.log (k+1)/Real.log k≤1+1/10^12 := by
  have hp:0<k:=by linarith
  have hlp:0<Real.log k:=by linarith
  have hh := Real.log_le_sub_one_of_pos (show 0<(k+1)/k from by positivity)
  rw [Real.log_div (by positivity : k+1≠0) hp.ne'] at hh
  have hfrac: (k+1)/k-1=1/k:=by field_simp;ring
  rw [hfrac] at hh
  have h1:1/k≤1/10^12:=by
    apply (div_le_div_iff₀ hp (by norm_num)).2
    simpa using hk
  apply (div_le_iff₀ hlp).2
  nlinarith

/-- The second rectangular factor is a power of 1+1/(k²−1).
An elementary Bernoulli comparison bounds it for all k≥10¹².
The exponent m is the number of outer coordinates and m≤k. -/
theorem rectangle_power_exp_upper (k:ℝ) (m:ℕ) (hk:10^12≤k)
    (hm:(m:ℝ)≤k) :
    (1+1/(k^2-1))^m≤1+1/10^10 := by
  have hk0:0<k:=by linarith
  have hden:0<k^2-1:=by nlinarith
  have hA:0≤1/(k^2-1):=by positivity
  have hlog:=Real.log_le_sub_one_of_pos (show 0<1+1/(k^2-1) from by linarith)
  have hl : Real.log (1+1/(k^2-1))≤1/(k^2-1):=by linarith
  have hB:(m:ℝ)*Real.log (1+1/(k^2-1))≤2/10^12:=by
    calc
      _ ≤ (m:ℝ)*(1/(k^2-1)):=mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
      _ ≤ k*(1/(k^2-1)):=mul_le_mul_of_nonneg_right hm hA
      _ ≤ 2/10^12 := by
        rw [mul_one_div]
        apply (div_le_iff₀ hden).2
        nlinarith [mul_nonneg (show 0≤k-10^12 by linarith) hk0.le]
  have hpos:0<1+1/(k^2-1):=by linarith
  rw [← Real.exp_log (pow_pos hpos m),Real.log_pow]
  apply le_trans (Real.exp_le_exp.mpr hB)
  -- exp small ≤ 1/(1-x) for x<1.
  have he: Real.exp (2/10^12:ℝ)≤1/(1-2/10^12):=by
    have hh := Real.log_le_sub_one_of_pos (show 0<(1-2/10^12:ℝ) by norm_num)
    have hneg : (2/10^12:ℝ)≤Real.log ((1-2/10^12)⁻¹) := by
      rw [Real.log_inv]; linarith
    rw [one_div,←Real.exp_log (inv_pos.mpr (by norm_num : 0<(1-2/10^12:ℝ)))]
    exact Real.exp_le_exp.mpr hneg
  exact he.trans (by norm_num)

theorem rectangle_upper_combined (k:ℝ) (m r:ℕ) (hk:10^12≤k)
    (hl:1≤Real.log k) (hm:(m:ℝ)≤k) (hr:r≤2) :
    (Real.log (k+1)/Real.log k)^(2*r)*(1+1/(k^2-1))^m≤1+1/10^9 := by
  have hk0:0<k:=by linarith
  have hlog:0≤Real.log (k+1)/Real.log k:=div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  have hA:=log_ratio_upper k hk hl
  have hB:=rectangle_power_exp_upper k m hk hm
  have hr':2*r≤4:=by omega
  have hC : (Real.log (k+1)/Real.log k)^(2*r)≤(1+1/10^12)^4 := by
    exact (pow_le_pow_left₀ hlog hA _).trans (pow_le_pow_right₀ (by norm_num) hr')
  calc
    _ ≤ (1+1/10^12)^4*(1+1/10^10) :=
      mul_le_mul hC hB (pow_nonneg (by
        have hden:0<k^2-1:=by nlinarith
        positivity) m) (by norm_num)
    _ ≤ _ := by norm_num

#print axioms log_ratio_upper
#print axioms rectangle_power_exp_upper
#print axioms rectangle_upper_combined
end Erdos287.CompactPole

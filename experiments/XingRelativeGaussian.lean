import XingGaussianRealLower
open scoped BigOperators
namespace Erdos287

/-- Divide out each positive Gaussian before multiplying. The relative
error remains cubic, even when the full Gaussian is extremely small. -/
theorem xing_relative_gaussian (u x:ℝ) (hu:0≤u) (hu1:u≤1) (hx:|x|≤1):
    ‖xingCenteredBernoulli u x/(xingGaussian u x:ℂ)-1‖≤4*|x|^3 := by
  have hG:0<xingGaussian u x:=Real.exp_pos _
  have hsq:x^2≤1:=by nlinarith [abs_le.mp hx,sq_nonneg (x-1),sq_nonneg (x+1)]
  have hvar:u*(1-u)*x^2/2≤1/2:=by
    have h0:u*(1-u)≤1:=by nlinarith [sq_nonneg u]
    nlinarith [mul_le_mul_of_nonneg_right h0 (sq_nonneg x)]
  have hhalf:(1/2:ℝ)≤xingGaussian u x:=by
    unfold xingGaussian
    have h:=Real.add_one_le_exp (-u*(1-u)*x^2/2)
    linarith
  have hnc:(xingGaussian u x:ℂ)≠0:=by exact_mod_cast hG.ne'
  rw [←div_self hnc,←sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hG]
  apply (div_le_iff₀ hG).mpr
  exact (xing_centered_gaussian u x hu hu1 hx).trans (by
    have h:=mul_le_mul_of_nonneg_left hhalf (show 0≤4*|x|^3 by positivity)
    nlinarith)

#print axioms xing_relative_gaussian
end Erdos287

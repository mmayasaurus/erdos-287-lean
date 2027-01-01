import XingCenteredTaylor
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

noncomputable def xingCenteredBernoulli (u x:ℝ):ℂ :=
  (1-(u:ℂ))*Complex.exp (-((u*x:ℝ):ℂ)*Complex.I)
    +(u:ℂ)*Complex.exp ((((1-u)*x:ℝ):ℂ)*Complex.I)

noncomputable def xingGaussian (u x:ℝ):ℝ := Real.exp (-u*(1-u)*x^2/2)

/-- Compare with the exponential Gaussian rather than the quadratic
polynomial. The extra fourth-order error is harmless for small x. -/
theorem xing_centered_gaussian (u x:ℝ) (hu:0≤u) (hu1:u≤1) (hx:|x|≤1):
    ‖xingCenteredBernoulli u x-(xingGaussian u x:ℂ)‖≤2*|x|^3 := by
  let v:=u*(1-u)*x^2/2
  have hv:0≤v:=by dsimp [v];positivity
  have hsq:x^2≤1:=by nlinarith [abs_le.mp hx,sq_nonneg (x-1),sq_nonneg (x+1)]
  have hvr:v≤x^2:=by
    dsimp [v]
    have h0:u*(1-u)≤1:=by nlinarith [sq_nonneg u]
    nlinarith [mul_le_mul_of_nonneg_right h0 (sq_nonneg x)]
  have hv1:v≤1:=hvr.trans hsq
  have he:=Real.abs_exp_sub_one_sub_id_le (x:= -v) (by rw [abs_neg,abs_of_nonneg hv];exact hv1)
  have he':|1-v-Real.exp (-v)|≤v^2:=by
    rw [show 1-v-Real.exp (-v)=-(Real.exp (-v)-1-(-v)) by ring,abs_neg]
    simpa using he
  have h4:v^2≤|x|^3:=by
    have h:=pow_le_pow_left₀ hv hvr 2
    have hxx:x^2=|x|^2:=(sq_abs x).symm
    calc
      _≤_:=h
      _=|x|^4:=by rw [hxx,←pow_mul]
      _≤_:=by
        rw [show 4=3+1 by decide,pow_add,pow_one]
        exact mul_le_of_le_one_right (by positivity) hx
  have ht:=xing_centered_bernoulli_taylor u x hu hu1 hx
  have htri:‖xingCenteredBernoulli u x-(xingGaussian u x:ℂ)‖≤
      ‖xingCenteredBernoulli u x-(1-(v:ℂ))‖+‖(1-(v:ℂ))-(xingGaussian u x:ℂ)‖:=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  apply htri.trans
  have h1:‖xingCenteredBernoulli u x-(1-(v:ℂ))‖≤|x|^3:=ht
  have h2:‖(1-(v:ℂ))-(xingGaussian u x:ℂ)‖≤|x|^3:=by
    rw [←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have hxg:xingGaussian u x=Real.exp (-v):=by unfold xingGaussian v; congr 1;ring
    rw [hxg]
    exact he'.trans h4
  linarith

/-- The centered characteristic factor and its Gaussian both have
norm at most one. -/
theorem xing_centered_norm_le_one (u x:ℝ) (hu:0≤u) (hu1:u≤1):
    ‖xingCenteredBernoulli u x‖≤1 := by
  unfold xingCenteredBernoulli
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu1),abs_of_nonneg hu,
    Complex.norm_exp,Complex.norm_exp]
  simp [Complex.mul_re]

theorem xing_gaussian_norm_le_one (u x:ℝ) (hu:0≤u) (hu1:u≤1):
    ‖(xingGaussian u x:ℂ)‖≤1:=by
  unfold xingGaussian
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
  have h:0≤u*(1-u)*x^2:=by positivity
  exact (Real.exp_le_exp.mpr (show -u*(1-u)*x^2/2≤0 by linarith)).trans_eq Real.exp_zero

#print axioms xing_centered_gaussian
#print axioms xing_centered_norm_le_one
#print axioms xing_gaussian_norm_le_one
end Erdos287

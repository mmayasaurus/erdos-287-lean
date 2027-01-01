import XingCyclicFullTail
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- A cubic Taylor remainder derived directly from the convergent
complex exponential series. -/
theorem xing_exp_cubic_remainder (z:ℂ) (hz:‖z‖≤1):
    ‖Complex.exp z-(1+z+z^2/2)‖≤‖z‖^3 := by
  have h:=Complex.exp_bound hz (n:=3) (by decide)
  norm_num [Finset.sum_range_succ] at h
  calc
    _=‖Complex.exp z-(z^2/2+z+1)‖:=by ring_nf
    _≤‖z‖^3*(2/9):=by convert h using 1 <;> ring
    _≤_:=by nlinarith [show 0≤‖z‖^3 by positivity]

/-- Center a Bernoulli factor by its exact mean. Its quadratic term is
the variance and every linear term cancels. -/
theorem xing_centered_bernoulli_taylor (u x:ℝ) (hu:0≤u) (hu1:u≤1) (hx:|x|≤1):
    ‖((1-(u:ℂ))*Complex.exp (-((u*x:ℝ):ℂ)*Complex.I)
        +(u:ℂ)*Complex.exp ((((1-u)*x:ℝ):ℂ)*Complex.I)) -
      (1-((u*(1-u)*x^2/2:ℝ):ℂ))‖≤|x|^3 := by
  let a:ℂ:= -((u*x:ℝ):ℂ)*Complex.I
  let b:ℂ:= (((1-u)*x:ℝ):ℂ)*Complex.I
  have ha:‖a‖=u*|x|:=by dsimp [a];simp [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg hu]
  have hb:‖b‖=(1-u)*|x|:=by
    dsimp only [b]
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr hu1)]
  have ha1:‖a‖≤1:=by rw [ha];nlinarith [mul_le_mul_of_nonneg_left hx hu]
  have hb1:‖b‖≤1:=by rw [hb];nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hu1)]
  have he:(1-(u:ℂ))*(1+a+a^2/2)+(u:ℂ)*(1+b+b^2/2)=
      1-((u*(1-u)*x^2/2:ℝ):ℂ):=by
    dsimp [a,b]
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  change ‖(1-(u:ℂ))*Complex.exp a+(u:ℂ)*Complex.exp b-_‖≤_
  rw [←he]
  have hsplit:(1-(u:ℂ))*Complex.exp a+(u:ℂ)*Complex.exp b-
        ((1-(u:ℂ))*(1+a+a^2/2)+(u:ℂ)*(1+b+b^2/2))=
      (1-(u:ℂ))*(Complex.exp a-(1+a+a^2/2))+(u:ℂ)*(Complex.exp b-(1+b+b^2/2)):=by ring
  rw [hsplit]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu1),abs_of_nonneg hu]
  have h1:=mul_le_mul_of_nonneg_left (xing_exp_cubic_remainder a ha1) (sub_nonneg.mpr hu1)
  have h2:=mul_le_mul_of_nonneg_left (xing_exp_cubic_remainder b hb1) hu
  rw [ha] at h1
  rw [hb] at h2
  have hv:0≤|x|^3:=by positivity
  have hpa:u^3≤1:=pow_le_one₀ hu hu1
  have hpb:(1-u)^3≤1:=pow_le_one₀ (sub_nonneg.mpr hu1) (by linarith)
  have h1':(1-u)*‖Complex.exp a-(1+a+a^2/2)‖≤(1-u)*(u^3*|x|^3):=by
    exact h1.trans (by rw [mul_pow])
  have h2':u*‖Complex.exp b-(1+b+b^2/2)‖≤u*((1-u)^3*|x|^3):=by
    exact h2.trans (by rw [mul_pow])
  have h3:=mul_le_mul_of_nonneg_right hpa hv
  have h4:=mul_le_mul_of_nonneg_right hpb hv
  calc
    _≤(1-u)*(u^3*|x|^3)+u*((1-u)^3*|x|^3):=add_le_add h1' h2'
    _≤(1-u)*(1*|x|^3)+u*(1*|x|^3):=add_le_add
      (mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hu1)) (mul_le_mul_of_nonneg_left h4 hu)
    _=_:=by ring

#print axioms xing_exp_cubic_remainder
#print axioms xing_centered_bernoulli_taylor
end Erdos287

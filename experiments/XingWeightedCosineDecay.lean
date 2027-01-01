import CenteredCharacterNorm
open scoped BigOperators
namespace Erdos287

/-- A Bernoulli factor with a bias bounded away from zero and one
still has a Gaussian modulus bound. -/
theorem xing_weighted_centered_decay (x u:ℝ)
    (hx:|x|≤1/2) (hu:0≤u) (hu1:u≤1) :
    ‖(1-(u:ℂ))+(u:ℂ)*Complex.exp (2*(Real.pi:ℂ)*(x:ℂ)*Complex.I)‖
      ≤Real.exp (-8*u*(1-u)*x^2) := by
  let z:ℝ:=Real.pi*x
  let c:ℂ:=(1-(u:ℂ))+(u:ℂ)*Complex.exp (2*(Real.pi:ℂ)*(x:ℂ)*Complex.I)
  have he:Complex.exp (2*(Real.pi:ℂ)*(x:ℂ)*Complex.I)=
      (Real.cos (2*z):ℂ)+(Real.sin (2*z):ℂ)*Complex.I:=by
    rw [show 2*(Real.pi:ℂ)*(x:ℂ)*Complex.I=((2*z:ℝ):ℂ)*Complex.I by dsimp [z];push_cast;ring,
      Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
  have hr:c.re=1-u+u*Real.cos (2*z):=by
    dsimp [c];rw [he];simp only [Complex.mul_re,Complex.add_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im]; ring
  have hi:c.im=u*Real.sin (2*z):=by
    dsimp [c];rw [he];simp only [Complex.mul_im,Complex.add_im,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im]; ring
  have hnorm:‖c‖^2=1-4*u*(1-u)*(Real.sin z)^2:=by
    rw [Complex.sq_norm,Complex.normSq_apply,hr,hi,Real.cos_two_mul,Real.sin_two_mul]
    rw [show Real.cos z^2=1-Real.sin z^2 by linarith [Real.sin_sq_add_cos_sq z]]
    have h:=Real.sin_sq_add_cos_sq z
    have hh:=congrArg (fun v:ℝ=>v*(4*u^2*(Real.sin z)^2)) h
    nlinarith
  have hpi:|z|≤Real.pi/2:=by
    dsimp [z];rw [abs_mul,abs_of_pos Real.pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left hx Real.pi_pos.le]
  have hsin:=Real.mul_abs_le_abs_sin hpi
  have hxsin:2*|x|≤|Real.sin z|:=by
    dsimp [z] at hsin
    rw [abs_mul,abs_of_pos Real.pi_pos] at hsin
    convert hsin using 1
    field_simp
  have hsq:4*x^2≤(Real.sin z)^2:=by
    have h:=pow_le_pow_left₀ (by positivity : 0≤2*|x|) hxsin 2
    rw [mul_pow, sq_abs, sq_abs] at h
    norm_num at h
    exact h
  have hprod:0≤4*u*(1-u):=by positivity
  have hupper:‖c‖^2≤Real.exp (-16*u*(1-u)*x^2):=by
    rw [hnorm]
    have h:=mul_le_mul_of_nonneg_left hsq hprod
    have h2:=Real.add_one_le_exp (-16*u*(1-u)*x^2)
    nlinarith
  have hpow:(Real.exp (-8*u*(1-u)*x^2))^2=Real.exp (-16*u*(1-u)*x^2):=by
    rw [pow_two,←Real.exp_add]
    congr 1
    ring
  change ‖c‖≤_
  by_contra! hn
  have hh:=pow_lt_pow_left₀ hn (Real.exp_pos _).le (by decide : 2≠0)
  rw [hpow] at hh
  linarith

#print axioms xing_weighted_centered_decay
end Erdos287

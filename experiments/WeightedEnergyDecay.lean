import WeightedTargetFourier
import ActualCenteredEnergy
open scoped BigOperators
namespace Erdos287
/-- A convex mixture of two character values admits the exact
squared-norm identity. The factor u(1-u) is the nonuniform variance. -/
theorem weighted_character_sq (z:ℂ) (u:ℝ) (hz:‖z‖=1) :
    ‖(u:ℂ)*z+(1-(u:ℂ))‖^2 =
    1-u*(1-u)*(4-‖1+z‖^2) := by
  have hz' : z.re^2+z.im^2=1:=by
    have hh:=Complex.sq_norm z
    rw [hz,Complex.normSq_apply] at hh
    nlinarith
  rw [Complex.sq_norm,Complex.sq_norm]
  simp only [Complex.normSq_apply,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.sub_re,Complex.one_re,
    Complex.add_im,Complex.mul_im,Complex.sub_im,Complex.one_im,add_zero,mul_zero,zero_sub,neg_zero]
  linear_combination (2*u^2-u)*hz'

theorem weighted_character_decay (p:ℕ) [NeZero p] (r:ZMod p) (u:ℝ)
    (hu:0≤u) (hu':u≤1):
    ‖(u:ℂ)*ZMod.stdAddChar r+(1-(u:ℂ))‖
      ≤ Real.exp (-4*u*(1-u)*((r.valMinAbs:ℝ)/p)^2) := by
  let x := (r.valMinAbs:ℝ)/p
  have hz:‖ZMod.stdAddChar r‖=1:=by
    rw [←ZMod.coe_valMinAbs r,ZMod.stdAddChar_coe,Complex.norm_exp]
    simp [Complex.mul_re,Complex.div_re,Complex.normSq_natCast]
  have hsq:=weighted_character_sq (ZMod.stdAddChar r) u hz
  rw [character_norm_from_rep p r r.valMinAbs (ZMod.coe_valMinAbs _)] at hsq
  change _=1-u*(1-u)*(4-(2*|Real.cos (Real.pi*x)|)^2) at hsq
  have hx:=centered_ratio_bound p r
  change |x|≤1/2 at hx
  have hpi: |Real.pi*x|≤Real.pi/2:=by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left hx Real.pi_pos.le]
  have hcos0:0≤Real.cos (Real.pi*x):=Real.cos_nonneg_of_mem_Icc
    ⟨by have h:=(abs_le.mp hpi).1;linarith,(abs_le.mp hpi).2⟩
  have hcos1:Real.cos (Real.pi*x)≤1:=Real.cos_le_one _
  have hcos:=Real.cos_le_one_sub_mul_cos_sq (show |Real.pi*x|≤Real.pi by linarith [Real.pi_pos])
  have he : 2/Real.pi^2*(Real.pi*x)^2=2*x^2:=by field_simp
  rw [he] at hcos
  have hg:4- (2*|Real.cos (Real.pi*x)|)^2≥8*x^2:=by
    rw [abs_of_nonneg hcos0]
    nlinarith [mul_nonneg hcos0 (sub_nonneg.mpr hcos1)]
  have hs:‖(u:ℂ)*ZMod.stdAddChar r+(1-(u:ℂ))‖^2≤1-8*u*(1-u)*x^2:=by
    rw [hsq]
    nlinarith [mul_le_mul_of_nonneg_left hg (mul_nonneg hu (sub_nonneg.mpr hu'))]
  have hh:=Real.add_one_le_exp (-8*u*(1-u)*x^2)
  have he2:Real.exp (-4*u*(1-u)*x^2)^2=Real.exp (-8*u*(1-u)*x^2):=by
    rw [pow_two,←Real.exp_add]
    congr 1
    ring
  change ‖(u:ℂ)*ZMod.stdAddChar r+(1-(u:ℂ))‖≤Real.exp (-4*u*(1-u)*x^2)
  nlinarith [Real.exp_pos (-4*u*(1-u)*x^2)]
#print axioms weighted_character_sq
#print axioms weighted_character_decay
end Erdos287

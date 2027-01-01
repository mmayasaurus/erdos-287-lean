import XingWeightedEnergyBound
open scoped BigOperators
namespace Erdos287

/-- Sign and whole-period translations do not change a Bernoulli norm. -/
theorem xing_weighted_phase_neg (u x:ℝ) :
    ‖(1-(u:ℂ))+(u:ℂ)*Complex.exp (2*(Real.pi:ℂ)*((-x:ℝ):ℂ)*Complex.I)‖ =
    ‖(1-(u:ℂ))+(u:ℂ)*Complex.exp (2*(Real.pi:ℂ)*(x:ℂ)*Complex.I)‖ := by
  let z:ℂ:=(1-(u:ℂ))+(u:ℂ)*Complex.exp (2*(Real.pi:ℂ)*(x:ℂ)*Complex.I)
  have hz:star z=(1-(u:ℂ))+(u:ℂ)*Complex.exp (2*(Real.pi:ℂ)*((-x:ℝ):ℂ)*Complex.I):=by
    dsimp [z]
    rw [map_add,map_sub,map_mul,← Complex.exp_conj]
    simp only [map_one,Complex.conj_ofReal,map_mul,Complex.conj_I,Complex.ofReal_neg,map_ofNat]
    congr 3
    ring
  rw [←hz]
  exact norm_star z

theorem xing_weighted_phase_shift (u x:ℝ) (a:ℤ) :
    ‖(1-(u:ℂ))+(u:ℂ)*Complex.exp (2*(Real.pi:ℂ)*((x+a:ℝ):ℂ)*Complex.I)‖ =
    ‖(1-(u:ℂ))+(u:ℂ)*Complex.exp (2*(Real.pi:ℂ)*(x:ℂ)*Complex.I)‖ := by
  have he:2*(Real.pi:ℂ)*((x+a:ℝ):ℂ)*Complex.I=
      2*(Real.pi:ℂ)*(x:ℂ)*Complex.I+(a:ℂ)*(2*(Real.pi:ℂ)*Complex.I):=by push_cast;ring
  rw [he,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

/-- Transfer the unsigned nearest distance estimator to the actual phase. -/
theorem xing_weighted_phase_distance (u:ℝ) (f n:ℤ) (hn:0<n) :
    ‖(1-(u:ℂ))+(u:ℂ)*Complex.exp (2*(Real.pi:ℂ)*(((f:ℝ)/n:ℝ):ℂ)*Complex.I)‖ =
    ‖(1-(u:ℂ))+(u:ℂ)*Complex.exp (2*(Real.pi:ℂ)*((((xingDist f n).toNat:ℝ)/n:ℝ):ℂ)*Complex.I)‖ := by
  let a:=xingNearest f n
  let r:=f-n*a
  have hnR:(0:ℝ)<n:=by exact_mod_cast hn
  have hsplit:(f:ℝ)/n=(r:ℝ)/n+a:=by
    dsimp [r];push_cast;field_simp;ring
  have hd:|r|=xingDist f n:=xing_nearest_dist f n hn
  have hp:0≤xingDist f n:=by rw [←hd];exact abs_nonneg _
  have hdR: (|(r:ℝ)|:ℝ)=(xingDist f n).toNat:=by
    rw [←Int.cast_abs,hd]
    exact_mod_cast (Int.toNat_of_nonneg hp).symm
  rw [hsplit,xing_weighted_phase_shift]
  by_cases hr:0≤r
  · have hrR:(0:ℝ)≤r:=by exact_mod_cast hr
    rw [abs_of_nonneg hrR] at hdR
    rw [hdR]
  · have hrR:(r:ℝ)≤0:=by exact_mod_cast (le_of_not_ge hr)
    rw [abs_of_nonpos hrR] at hdR
    have hneg:(r:ℝ)/n= -((xingDist f n).toNat:ℝ)/n:=by rw [←hdR,neg_neg]
    rw [hneg,neg_div,xing_weighted_phase_neg]

#print axioms xing_weighted_phase_neg
#print axioms xing_weighted_phase_shift
#print axioms xing_weighted_phase_distance
end Erdos287

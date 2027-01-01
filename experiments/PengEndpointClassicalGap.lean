import PengFiniteMomentBarrier
import Mathlib.Analysis.Complex.ExponentialBounds
namespace Erdos287
/-- In the ideal limiting cyclic template, both endpoint placement
and the half-level pair-moment bound can succeed only if the
required lower endpoint is strictly below one third of M. -/
theorem peng_half_level_endpoint_threshold (G d c alpha:ℝ)
    (hd:0<d) (hc:c≤d) (ha:0<alpha)
    (hgeom:alpha*(G-d)<c) (hclass:4≤G/d):
    alpha<1/3 := by
  have hG:4*d≤G:=(le_div_iff₀ hd).mp hclass
  have hh:3*d≤G-d:=by linarith
  have h:=mul_le_mul_of_nonneg_left hh ha.le
  nlinarith
/-- A vanishing improvement in the endpoint m/M cannot remove the
positive constant gap between 1/e and 1/3. -/
theorem peng_small_endpoint_saving_insufficient (alpha eps:ℝ)
    (heps:eps≤1/100) (h:1/Real.exp 1-eps≤alpha):
    ¬alpha<1/3 := by
  have hexp:Real.exp 1 < 11/4 := by
    have hh:=Real.exp_one_lt_d9
    linarith
  have hp:0<Real.exp 1:=Real.exp_pos _
  have hlow:(4:ℝ)/11<1/Real.exp 1:=by
    apply (lt_div_iff₀ hp).mpr
    linarith
  linarith
#print axioms peng_half_level_endpoint_threshold
#print axioms peng_small_endpoint_saving_insufficient
end Erdos287

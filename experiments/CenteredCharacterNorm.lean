import FourierEnergyBridge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
open scoped BigOperators
namespace Erdos287

/-- The modulus of 1+e^(2πix) is exactly 2|cos(πx)|. -/
theorem norm_one_add_exp_double (x:ℝ) :
    ‖1+Complex.exp (2*(Real.pi:ℂ)*(x:ℂ)*Complex.I)‖ =
      2*|Real.cos (Real.pi*x)| := by
  let z : ℂ := (Real.pi:ℂ)*(x:ℂ)*Complex.I
  have he : 1+Complex.exp (2*(Real.pi:ℂ)*(x:ℂ)*Complex.I)=
      Complex.exp z * (2*Complex.cos ((Real.pi:ℂ)*(x:ℂ))) := by
    rw [Complex.cos]
    have h1 : 2*(Real.pi:ℂ)*(x:ℂ)*Complex.I=z+z := by dsimp [z];ring
    rw [h1,Complex.exp_add]
    have h2 : -((Real.pi:ℂ)*(x:ℂ))*Complex.I=-z := by dsimp [z];ring
    change 1+Complex.exp z*Complex.exp z=
      Complex.exp z*(2*((Complex.exp z+Complex.exp (-((Real.pi:ℂ)*(x:ℂ))*Complex.I))/2))
    rw [h2,Complex.exp_neg]
    have hne := Complex.exp_ne_zero z
    field_simp
    ring
  rw [he,norm_mul,norm_mul]
  have hz : ‖Complex.exp z‖=1 := by
    dsimp [z]
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  rw [hz,one_mul]
  norm_num
  rw [←Complex.ofReal_mul,←Complex.ofReal_cos,Complex.norm_real,Real.norm_eq_abs]

/-- Use any integer representative of a cyclic residue to evaluate
    its factor norm: the representant need not be the least residue. -/
theorem character_norm_from_rep (p:ℕ) [NeZero p] (r:ZMod p) (a:ℤ)
    (ha:(a:ZMod p)=r) :
    ‖1+ZMod.stdAddChar r‖=2*|Real.cos (Real.pi*((a:ℝ)/p))| := by
  rw [←ha,ZMod.stdAddChar_coe]
  have hq : 2*(Real.pi:ℂ)*Complex.I*(a:ℂ)/p =
      2*(Real.pi:ℂ)*(((a:ℝ)/p:ℝ):ℂ)*Complex.I := by push_cast;ring
  rw [hq,norm_one_add_exp_double]

#print axioms norm_one_add_exp_double
#print axioms character_norm_from_rep
end Erdos287

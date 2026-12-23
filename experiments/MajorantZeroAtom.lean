module
public import GeneralPairMajorant
public import Mathlib.Analysis.Complex.Trigonometric
@[expose] public section
namespace Erdos287
/-- Coefficients are nonnegative and normalize to one for the
probability majorant on 0, ±2, ±3. -/
theorem general_majorant_probability :
    (0:ℚ)≤491/1000 ∧ 0≤(2957/10000:ℚ)/2 ∧ 0≤(2133/10000:ℚ)/2 ∧
    (491/1000:ℚ)+2*((2957/10000)/2)+2*((2133/10000)/2)=1 := by decide +kernel
/-- The zero atom improves from Rosa's 1/2-1/256 to 491/1000. -/
theorem general_majorant_zero_atom :
    (491/1000:ℚ)<1/2-1/256 ∧
    (1/2:ℚ)-491/1000 > 2*(1/256:ℚ) := by decide +kernel
#print axioms general_majorant_zero_atom
end Erdos287

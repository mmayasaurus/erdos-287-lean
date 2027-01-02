import CompactPengActualMellinInverse
import CompactPengDecorationMajorant
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform
set_option maxHeartbeats 1000000
/-- One exact divisor coefficient comes from evaluating the normalized
primitive at the logarithmic divisor height. -/
theorem compact_primitive_divisor_coeff (P:ℝ→ℂ) (N:ℝ) (d:ℕ)
    (hc:Continuous (fun t:ℝ=>(Real.exp t:ℂ)*P t))
    (hi:Integrable (fun t:ℝ=>(Real.exp t:ℂ)*P t))
    (hFI:Integrable (𝓕 (fun t:ℝ=>(Real.exp t:ℂ)*P t))) :
    (∫ s,compactPrimitiveMellin P s*oneDivisorFactor N d s)=
      (ArithmeticFunction.moebius d:ℂ)*P (Real.log d/Real.log N) :=by
  have hEq:(fun s=>compactPrimitiveMellin P s*oneDivisorFactor N d s)=
      fun s=>(ArithmeticFunction.moebius d:ℂ)*(compactPrimitiveMellin P s*compactMellinExponential (Real.log d/Real.log N) s):=by
    funext s
    unfold oneDivisorFactor mellinExponential compactMellinExponential compactFrequency
    ring_nf
  rw [hEq,integral_const_mul,←compact_primitive_mellin_inverse P hc hi hFI]
#print axioms compact_primitive_divisor_coeff
end
end Erdos287.CompactPole

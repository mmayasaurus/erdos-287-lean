import CompactPengKernelPrimitiveDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
namespace Erdos287.CompactPole
open MeasureTheory
open scoped Interval

/-- The actual finite upper-endpoint primitive has derivative -f.
When f vanishes past b this is also the improper tail integral. -/
theorem kernel_actual_primitive_deriv (f:ℝ→ℝ) (b:ℝ) (hf:Continuous f) :
    deriv (fun t=>∫ y in t..b, f y) = fun t=>-f t := by
  funext t
  have h := intervalIntegral.integral_hasDerivAt_left (hf.intervalIntegrable t b)
        hf.aestronglyMeasurable.stronglyMeasurableAtFilter (hf.continuousAt)
  exact h.deriv

#print axioms kernel_actual_primitive_deriv
end Erdos287.CompactPole

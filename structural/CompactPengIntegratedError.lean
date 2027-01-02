-- Low/high-frequency integration step, following Peng's SmallJointMainTerm.
import CompactPengJointPointwise
open MeasureTheory Set Filter
namespace Erdos287.CompactPole
noncomputable section
set_option maxHeartbeats 500000
theorem compact_integrated_error {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (F G : X → ℂ) (W : X → ℝ) (T : Set X)
    (hF : Integrable F μ) (hG : Integrable G μ) (hW : Integrable W μ)
    (hT : MeasurableSet T) {E B C D : ℝ} (hE : 0 ≤ E)
    (hW0 : ∀ z, 0 ≤ W z)
    (hlow : ∀ z ∉ T, ‖F z - G z‖ ≤ E * W z)
    (hB : ∫ z, W z ∂μ ≤ B)
    (hC : ∫ z in T, ‖F z‖ ∂μ ≤ C)
    (hD : ∫ z in T, ‖G z‖ ∂μ ≤ D) :
    ‖(∫ z, F z ∂μ) - ∫ z, G z ∂μ‖ ≤ E*B+C+D := by
  have hmajor : Integrable (fun z ↦ E*W z + T.indicator (fun z ↦ ‖F z‖+‖G z‖) z) μ :=
    (hW.const_mul E).add ((hF.norm.add hG.norm).indicator hT)
  have hpoint : ∀ z, ‖F z-G z‖ ≤ E*W z + T.indicator (fun z ↦ ‖F z‖+‖G z‖) z := by
    intro z
    by_cases hz : z ∈ T
    · rw [Set.indicator_of_mem hz]
      exact (norm_sub_le _ _).trans (le_add_of_nonneg_left (mul_nonneg hE (hW0 _)))
    · rw [Set.indicator_of_notMem hz, add_zero]
      exact hlow z hz
  rw [← integral_sub hF hG]
  calc
    _ ≤ ∫ z, ‖F z - G z‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, E*W z + T.indicator (fun z ↦ ‖F z‖+‖G z‖) z ∂μ :=
      integral_mono (hF.sub hG).norm hmajor hpoint
    _ = E*(∫ z, W z ∂μ) + ((∫ z in T, ‖F z‖ ∂μ) + ∫ z in T, ‖G z‖ ∂μ) := by
      calc
        _ = (∫ z, E*W z ∂μ) + ∫ z, T.indicator (fun z ↦ ‖F z‖+‖G z‖) z ∂μ := by
          exact integral_add (hW.const_mul E) ((hF.norm.add hG.norm).indicator hT)
        _ = _ := by
          rw [integral_const_mul, integral_indicator hT]
          congr 1
          exact integral_add hF.norm.integrableOn hG.norm.integrableOn
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hB hE]
#print axioms compact_integrated_error
end
end Erdos287.CompactPole

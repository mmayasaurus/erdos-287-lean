import CompactPengActualJointIntegrands
import CompactPengCappedEuler
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter Erdos287.ZeroMomentMellin Erdos287.SinglePrimeMoment
set_option maxHeartbeats 1000000
/-- Absolute dominated Fubini transfers any integrable kernel density
through a countable decoration expansion. The majorant is scalar and
independent of the frequency. -/
theorem compact_decoration_fubini {ι Ω:Type*} [Countable ι] [MeasurableSpace Ω]
    (μ:Measure Ω) (F:Ω→ℂ) (hF:Integrable F μ)
    (w:ι→Ω→ℂ) (hw:∀ a, AEStronglyMeasurable (w a) μ)
    (C:ι→ℝ) (hC:Summable C) (h0:∀ a,0≤C a)
    (hbound:∀ a,∀ᵐ z ∂μ, ‖w a z‖≤C a) :
    (∫ z,F z*(∑' a,w a z) ∂μ)=∑' a,∫ z,F z*w a z ∂μ :=by
  have hi (a:ι):Integrable (fun z=>F z*w a z) μ:=by
    apply (hF.norm.const_mul (C a)).mono'
    · exact hF.aestronglyMeasurable.mul (hw a)
    · filter_upwards [hbound a] with z hz
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hs:Summable (fun a=>∫ z, ‖F z*w a z‖ ∂μ):=by
    apply (hC.mul_right (∫ z,‖F z‖ ∂μ)).of_nonneg_of_le (fun a=>integral_nonneg fun _=>norm_nonneg _)
    intro a
    rw [←integral_const_mul]
    apply integral_mono_ae (hi a).norm (hF.norm.const_mul _)
    filter_upwards [hbound a] with z hz
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans_eq (mul_comm _ _)
  calc
    _ = ∫ z,∑' a,F z*w a z ∂μ:=by
      apply integral_congr_ae
      exact Eventually.of_forall fun z=>by dsimp only; rw [tsum_mul_left]
    _ = _:=(integral_tsum_of_summable_integral_norm hi hs).symm
#print axioms compact_decoration_fubini
end
end Erdos287.CompactPole

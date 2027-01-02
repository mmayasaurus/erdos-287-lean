import CompactPengSmallProfileMellin
import Mathlib.Analysis.Fourier.Inversion
open MeasureTheory
open scoped FourierTransform
namespace Erdos287.CompactPole
noncomputable section
set_option maxHeartbeats 1000000
theorem compact_small_mellin_mass (u : ℝ → ℝ) (a : ℝ)
    (ha : 0 < a) (hU : ∀ t ≤ 0, u t = 1)
    (hcont : Continuous (fun t ↦ ((Real.exp t * compactSmallProfile u a t : ℝ):ℂ)))
    (hI : Integrable (fun t ↦ ((Real.exp t * compactSmallProfile u a t : ℝ):ℂ)))
    (hFI : Integrable (𝓕 (fun t ↦ ((Real.exp t * compactSmallProfile u a t : ℝ):ℂ)))) :
    (∫ s, compactSmallMellin u a s) = 1 := by
  let F : ℝ → ℂ := fun t ↦ ((Real.exp t * compactSmallProfile u a t : ℝ):ℂ)
  have hzero : F 0 = 1 := by
    dsimp [F]; rw [compact_small_profile_one u a 0 ha le_rfl ha.le hU]; simp
  have hinv : (∫ w, 𝓕 F w) = F 0 := by
    have h := hI.fourierInv_fourier_eq hFI (hcont.continuousAt (x:=0))
    rw [Real.fourierInv_eq_fourier_neg, neg_zero, Real.fourier_real_eq_integral_exp_smul] at h
    simpa only [F, Complex.ofReal_zero, zero_mul, mul_zero, Complex.exp_zero, one_smul] using h
  unfold compactSmallMellin
  change (∫ s, ((2*Real.pi:ℝ):ℂ)⁻¹ * 𝓕 F (-s/(2*Real.pi))) = _
  rw [integral_const_mul]
  have hp : 0 < 2*Real.pi := by positivity
  have hn : (∫ s, 𝓕 F (-s/(2*Real.pi))) = (2*Real.pi) • (∫ w, 𝓕 F w) := by
    have h := Measure.integral_comp_div (𝓕 F) (-(2*Real.pi))
    simpa only [div_neg, neg_div, abs_neg, abs_of_pos hp] using h
  rw [hn, hinv, hzero, Complex.real_smul, mul_one]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne')
#print axioms compact_small_mellin_mass
end
end Erdos287.CompactPole

import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Tactic
open MeasureTheory
open scoped FourierTransform
namespace Erdos287.CompactPole

/-- Actual Fourier decay from integrable derivatives, using Mathlib's
integration-by-parts theorem rather than a new analytic hypothesis. -/
theorem kernel_fourier_decay (f:ℝ→ℂ) (n:ℕ) (u A B:ℝ)
    (hf:ContDiff ℝ n f)
    (hI:∀ j≤n, Integrable (iteratedDeriv j f))
    (hA: (∫ v, ‖f v‖)≤A)
    (hB: (∫ v, ‖iteratedDeriv n f v‖)≤B) :
    (1+|u|)^n*‖𝓕 f u‖≤(2:ℝ)^n*(A+((2*Real.pi)^n)⁻¹*B) := by
  have hP : (1+|u|)^n ≤ (2:ℝ)^n*(1+|u|^n) := by
    by_cases hu:|u|≤1
    · calc
        _ ≤ (2:ℝ)^n := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ _ := by
          have hq:0≤|u|^n:=by positivity
          nlinarith [mul_nonneg hq (show 0≤(2:ℝ)^n by positivity)]
    · have hu':1≤|u|:=by linarith
      calc
        _ ≤ (2*|u|)^n := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = (2:ℝ)^n*|u|^n := by rw [mul_pow]
        _ ≤ _ := by gcongr; linarith
  have he:=Real.one_add_pow_mul_norm_fourier_le hf hI u
  calc
    _ ≤ ((2:ℝ)^n*(1+|u|^n))*‖𝓕 f u‖ := mul_le_mul_of_nonneg_right hP (norm_nonneg _)
    _ = (2:ℝ)^n*((1+|u|^n)*‖𝓕 f u‖) := by ring
    _ ≤ (2:ℝ)^n*((∫ v, ‖f v‖)+((2*Real.pi)^n)⁻¹*∫ v, ‖iteratedDeriv n f v‖) := by gcongr
    _ ≤ _ := by gcongr

#print axioms kernel_fourier_decay
end Erdos287.CompactPole

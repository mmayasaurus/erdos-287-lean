import CompactPengKernelCompactFourier
import Mathlib.Tactic
open MeasureTheory
open scoped Nat FourierTransform
namespace Erdos287.CompactPole

/-- Numerical transfer from the actual compact Fourier bound to the
weight envelope, with one explicit factor compensating for (1+|u|)^m.
For application the derivative cap D includes the left-extension cost. -/
theorem kernel_fourier_envelope (f:ℝ→ℂ) (m:ℕ) (u D:ℝ)
    (hf:ContDiff ℝ m f) (hs:tsupport f⊆Set.Icc (-1) 1)
    (hD:0≤D)
    (hA:∀ t∈Set.Icc (-1:ℝ) 1, ‖f t‖≤D)
    (hB:∀ t∈Set.Icc (-1:ℝ) 1, ‖iteratedDeriv m f t‖≤D) :
    (1+|u|)^m*‖𝓕 f u‖≤4*2^m*D := by
  have he:=kernel_compact_fourier_decay f m (-1) 1 D D u (by norm_num) hf hs hA hB
  have hp:1≤(2*Real.pi)^m := one_le_pow₀ (by linarith [Real.one_le_pi_div_two])
  have hi:((2*Real.pi)^m)⁻¹≤1 := (inv_le_one₀ (by positivity)).2 hp
  have hD':0≤(1-(-1:ℝ))*D:=by positivity
  calc
    _ ≤ (2:ℝ)^m*((1-(-1:ℝ))*D+((2*Real.pi)^m)⁻¹*((1-(-1:ℝ))*D)) := he
    _ ≤ (2:ℝ)^m*((1-(-1:ℝ))*D+1*((1-(-1:ℝ))*D)) := by gcongr
    _ = _ := by ring

#print axioms kernel_fourier_envelope
end Erdos287.CompactPole

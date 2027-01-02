import CompactPengKernelAllCellBudget
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
open MeasureTheory Set Filter
namespace Erdos287.CompactPole
noncomputable section
set_option maxHeartbeats 0

/-- Decay with two spare derivatives pays the actual one-dimensional
weighted integral. Adapted from Peng's FourierTails.lean, with the
Mellin density and derivative budget as explicit parameters. -/
theorem compact_weighted_integral (f : ℝ → ℂ) (r m : ℕ) (C:ℝ)
    (hf:Continuous f) (hC:0≤C) (hr:r+2≤m)
    (hb:∀ s, (1+|s|)^m*‖f s‖≤C) :
    Integrable (fun s : ℝ => ‖f s‖ * (1+|s|)^r) ∧
    (∫ s : ℝ, ‖f s‖ * (1+|s|)^r) ≤ 4*C := by
  let g:ℝ→ℝ:=fun s=>‖f s‖*(1+|s|)^r
  have hg:Continuous g:=hf.norm.mul (by fun_prop)
  have hpos:∀ s, 0≤g s:=fun s=>by dsimp [g]; positivity
  have hpoint:∀ s, g s≤C*(1+s^2)⁻¹:=by
    intro s
    apply (le_mul_inv_iff₀ (by positivity : 0<1+s^2)).mpr
    calc
      _≤g s*(1+|s|)^2:=mul_le_mul_of_nonneg_left
        (by nlinarith [sq_abs s, abs_nonneg s]) (hpos s)
      _=(1+|s|)^(r+2)*‖f s‖:=by dsimp [g]; rw [pow_add];ring
      _≤(1+|s|)^m*‖f s‖:=mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith [abs_nonneg s]) hr) (norm_nonneg _)
      _≤C:=hb s
  have hi:Integrable g:=by
    apply (integrable_inv_one_add_sq.const_mul C).mono' hg.aestronglyMeasurable
    apply Eventually.of_forall
    intro s
    rw [Real.norm_eq_abs, abs_of_nonneg (hpos s)]
    exact hpoint s
  refine ⟨hi,?_⟩
  change (∫ s,g s)≤4*C
  calc
    _≤∫ s:ℝ,C*(1+s^2)⁻¹:=integral_mono hi (integrable_inv_one_add_sq.const_mul C) hpoint
    _=C*Real.pi:=by rw [integral_const_mul, integral_univ_inv_one_add_sq]
    _≤4*C:=by nlinarith [Real.pi_lt_four, mul_nonneg hC (show 0≤4-Real.pi by linarith [Real.pi_lt_four])]

/-- A sum of at most k^k tensor cells, each with a verified Fourier
envelope, has a uniform weighted pair bound. No independence or
cancellation assumption is imposed on the complex sum. -/
theorem compact_tensor_budget (k:ℕ) (hk:26≤k) :
    (((k:ℝ)^k)*(4*(2:ℝ)^(k^3))^k)^2≤(2:ℝ)^(k^5) := by
  have htwo : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast k.lt_two_pow_self.le
  have hB : 4 * (2 : ℝ) ^ (k ^ 3) = (2 : ℝ) ^ (k ^ 3 + 2) := by rw [pow_add]; norm_num; ring
  have he : 2 * (k * k + k * (k ^ 3 + 2)) ≤ k ^ 5 := by
    have hkpos : 0 < k := by omega
    have hk4 : k ≤ k ^ 4 := Nat.le_self_pow (by decide) k
    have hk24 : k ^ 2 ≤ k ^ 4 := Nat.pow_le_pow_right hkpos (by decide)
    calc
      2 * (k * k + k * (k ^ 3 + 2)) = 2 * k ^ 2 + 2 * k ^ 4 + 4 * k := by ring
      _ ≤ 8 * k ^ 4 := by omega
      _ ≤ k * k ^ 4 := Nat.mul_le_mul_right _ (by omega)
      _ = k ^ 5 := by ring
  calc
    _ ≤ (((2 : ℝ) ^ k) ^ k * (4 * (2 : ℝ) ^ (k ^ 3)) ^ k) ^ 2 :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) htwo k) (by positivity)) 2
    _ = (2 : ℝ) ^ (2 * (k * k + k * (k ^ 3 + 2))) := by
      rw [hB, ← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]
      congr 1
      ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) he

#print axioms compact_weighted_integral
#print axioms compact_tensor_budget
end
end Erdos287.CompactPole
